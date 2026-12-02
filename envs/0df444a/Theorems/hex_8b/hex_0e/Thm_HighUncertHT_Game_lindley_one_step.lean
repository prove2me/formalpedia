-- Prove2me | Theorems.hex_8b.hex_0e.Thm_HighUncertHT_Game_lindley_one_step
-- name    : HighUncertHT.Game.lindley_one_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:10:48.44579+00:00
-- url     : https://prove2.me/theorems/8b0e020e-a602-5e06-b225-7272a4d59ffa
-- title:
--   One-step Taylor expansion for the Lindley chain (eq. (63))
-- statement:
--   This is the one-step (conditional) form of the second-order Taylor expansion (63) used in the verification argument of §7 for the Lindley (workload) chain.
--
--   Let $u:[0,\infty)\to\mathbb R$ be $C^2$ on $[0,\infty)$ (one-sided derivatives at $0$) with $u'(0)=0$ and linear growth $|u(w)|\le C(1+w)$. For $n\ge1$ and $y\in\mathbb R^L$ write the scaled increment of the workload chain as
--   $$\Delta_n(y)=n^{-1/2}\Big(\sum_{\ell=1}^L y_\ell-1\Big),$$
--   so that one step of the Lindley recursion is $w\mapsto (w+\Delta_n(J))^+$. Fix $R\ge0$ and $\varepsilon>0$. Then there are constants $D\ge0$ and $h_0>0$ such that for every $n\ge1$ with $n^{-1/2}\le h_0$, every choice of admissible job-size laws $\pi^\ell\in\Pi^{\ell n}$ ($\ell=1,\dots,L$), with $\nu=\pi^1\otimes\cdots\otimes\pi^L$, and every $w\in[0,R]$,
--   $$\Big|\,\mathbb E_\nu\big[u((w+\Delta_n)^+)\big]-u(w)-\frac1n\sum_{\ell=1}^L\bar H\big(u'(w),u''(w),b^{\pi^\ell,\ell n},q^{\pi^\ell}\big)-\frac{u''(w)}{2n^2}\Big(\sum_{\ell}b^{\pi^\ell,\ell n}\Big)^2\Big|\le \varepsilon\,\mathbb E_\nu[\Delta_n^2]+2\varepsilon\,\mathbb E_\nu[(w+\Delta_n)^-]+D\,\mathbb E_\nu[\Delta_n^4].$$
--   Here $\bar H(v_1,v_2,b,q)=bv_1+qv_2$, $b^{\pi,\ell n}$ is the scaled drift and $q^{\pi}$ the half-variance of the law $\pi$.
--
--   This is the per-step estimate behind (63): it identifies the conditional mean of the increment $u(W_k)-u(W_{k-1})$ with $n^{-1}\sum_\ell \bar H$ up to errors that vanish after summation over $O(n)$ steps, with the reflection at $0$ contributing only through $(w+\Delta_n)^-$ (the regulator increment).
--
--   **Formalization Note** The product law is `Measure.pi`; the drift and half-variance are the platform definitions `drift` and `halfVar`, and $u',u''$ are the one-sided derivatives `d1`, `d2`.
-- source:
--   Atar, Castiel, Shadmi, Scheduling in the high-uncertainty heavy traffic regime, arXiv:2204.05733v1, §7, pp. 32-33, eqs. (58), (63) (Taylor expansion of u along the Lindley chain)

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_5f.hex_d3.Def_HighUncertHT_Game_HJB

namespace HighUncertHT.Game

open MeasureTheory

theorem lindley_one_step {L : ℕ} (S : Setting L) {u : ℝ → ℝ} (hC : ContDiffOn ℝ 2 u (Set.Ici 0))
    (hd0 : d1 u 0 = 0) {C : ℝ} (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w)) {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ D h₀ : ℝ, 0 ≤ D ∧ 0 < h₀ ∧ ∀ n : ℕ, 1 ≤ n → (Real.sqrt n)⁻¹ ≤ h₀ →
      ∀ π : Fin L → ProbabilityMeasure ℝ, (∀ ℓ, π ℓ ∈ S.cls n ℓ) → ∀ w : ℝ, 0 ≤ w → w ≤ R →
      |∫ y, u (max (w + (Real.sqrt n)⁻¹ * (∑ ℓ, y ℓ - 1)) 0)
            ∂(Measure.pi fun ℓ => (π ℓ : Measure ℝ)) - u w -
          (n : ℝ)⁻¹ * ∑ ℓ, Hbar (d1 u w) (d2 u w) (drift (π ℓ) (S.μ ℓ) n) (halfVar (π ℓ)) -
          d2 u w * (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 / (2 * (n : ℝ) ^ 2)| ≤
        ε * ∫ y, ((Real.sqrt n)⁻¹ * (∑ ℓ, y ℓ - 1)) ^ 2 ∂(Measure.pi fun ℓ => (π ℓ : Measure ℝ)) +
        2 * ε * ∫ y, max (-(w + (Real.sqrt n)⁻¹ * (∑ ℓ, y ℓ - 1))) 0
            ∂(Measure.pi fun ℓ => (π ℓ : Measure ℝ)) +
        D * ∫ y, ((Real.sqrt n)⁻¹ * (∑ ℓ, y ℓ - 1)) ^ 4 ∂(Measure.pi fun ℓ => (π ℓ : Measure ℝ)) := by
  sorry

end HighUncertHT.Game
