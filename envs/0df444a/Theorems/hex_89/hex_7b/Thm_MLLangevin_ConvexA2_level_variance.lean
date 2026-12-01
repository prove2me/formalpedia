-- Prove2me | Theorems.hex_89.hex_7b.Thm_MLLangevin_ConvexA2_level_variance
-- name    : MLLangevin.ConvexA2.level_variance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:35:58.414681+00:00
-- url     : https://prove2.me/theorems/897b88a3-3a91-5bb1-b148-44c458e6adbd
-- title:
--   Variance of a level of the multilevel pathwise average ($\mathfrak a=2$)
-- statement:
--   This is the variance bound for one level of the multilevel pathwise average, in the strongly contractive setting with $\mathfrak a = 2$. It is a discrete-time version of Lemma 3.2 of the source, with explicit constants.
--
--   **Setting.** Let $b:\mathbb R^d\to\mathbb R^d$ be $L$-Lipschitz and $C^2$ with bounded first and second derivatives. Assume $b$ satisfies $(\mathcal C_\alpha)$, i.e. $\langle b(x)-b(y),x-y\rangle\le-\alpha|x-y|^2$, with $0<\alpha\le\min(L,1)$. Let $\sigma>0$. Let the coarse step $h$ satisfy
--   $$0<h\le\min\Big(\frac{\alpha}{2L^2},\frac12\Big).$$
--
--   Let $(\zeta_j)_{j\ge0}$ be i.i.d. $\mathcal N(0,\tfrac h2 I_d)$ (the law $\mathtt{noiseLaw}\,d\,(h/2)$). These are the Brownian increments on the fine grid $\tfrac h2\mathbb N$.
--
--   **The two chains.** Both chains start at $x_0$.
--
--   1. The fine Euler chain $X_j$ has step $h/2$: $X_{j+1}=X_j+\tfrac h2 b(X_j)+\sigma\zeta_j$.
--   2. The coarse Euler chain $Y_n$ has step $h$ and is driven by the paired increments: $Y_{n+1}=Y_n+h\,b(Y_n)+\sigma(\zeta_{2n}+\zeta_{2n+1})$.
--
--   For a $K$-Lipschitz $f:\mathbb R^d\to\mathbb R$, the level difference at coarse time $n$ is
--   $$D_n=f(X_{2n})-f(Y_n).$$
--
--   **Statement.** Let $\lambda=L^2/\alpha$ and $\Upsilon=\Upsilon_2^2(x_0)$ (the constant of (19) in the source). Let $N\in\mathbb N$, and let $w_0,\dots,w_{N-1}$ be weights with $0\le w_n\le\eta$. Then
--   $$\operatorname{Var}\Big(\sum_{n<N}w_nD_n\Big)\le\frac{46\,\eta\,\big(\sum_{n<N}w_n\big)K^2\,(h\lambda)\,\Upsilon\,\max(\lambda,1)\,\big(4+2\log(1/h)\big)}{\alpha}.$$
--
--   **Role.** The time integral $\int_\tau^T\big(f(\bar X^{h/2}_{\underline s_h})-f(\bar X^{h}_{\underline s_h})\big)\,ds$ appearing in the multilevel estimator is exactly such a weighted sum, with $\eta=h$ and $\sum_n w_n=T-\tau$. The bound therefore gives the variance of level $r$ as $O\big(h^2\log(1/h)/(T_r-\tau)\big)$, which is the $\mathfrak a=2$ case of Lemma 3.2. The factor $h\lambda\le 1/2$ is dimensionless.
--
--   **Formalization Note.** The statement lives on the canonical noise space $(\mathbb R^d)^{\mathbb N}$ with $\mathtt{noiseLaw}\,d\,(h/2)$. The chains are written with `eulerSeq`, and the variance is written as $\int(S-\int S)^2$.
-- source:
--   M. Egéa and F. Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, Section 3, Lemma 3.2 (variance of one level; covariance argument with the function phi of (36)), specialised to a = 2 with the discrete confluence bound of Proposition 5.1(iii)

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_cb.hex_39.Def_MLLangevin_ConvexA2_DriftNorms

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

namespace MLLangevin.ConvexA2

theorem level_variance {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hα1 : α ≤ 1) (hb2 : C2Bounded b) (hσ : 0 < σ)
    (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (hh1 : h ≤ 1 / 2)
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (x₀ : SDEState d)
    (N : ℕ) (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) :
    ∫ z, (∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ (h / 2) x₀ z (2 * n))
          - f (eulerSeq b σ h x₀ (fun k => z (2 * k) + z (2 * k + 1)) n))
        - ∫ y, ∑ n ∈ Finset.range N, w n * (f (eulerSeq b σ (h / 2) x₀ y (2 * n))
          - f (eulerSeq b σ h x₀ (fun k => y (2 * k) + y (2 * k + 1)) n)) ∂noiseLaw d (h / 2)) ^ 2
        ∂noiseLaw d (h / 2)
      ≤ 46 * η * (∑ n ∈ Finset.range N, w n) * (K : ℝ) ^ 2 * (h * (L ^ 2 / α))
        * Upsilon2Sq b σ α L x₀ * max (L ^ 2 / α) 1 * (4 + 2 * Real.log (1 / h)) / α := by sorry

end MLLangevin.ConvexA2
