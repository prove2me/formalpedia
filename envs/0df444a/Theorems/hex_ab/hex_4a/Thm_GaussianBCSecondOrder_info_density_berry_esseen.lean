-- Prove2me | Theorems.hex_ab.hex_4a.Thm_GaussianBCSecondOrder_info_density_berry_esseen
-- name    : GaussianBCSecondOrder.info_density_berry_esseen
-- status  : Proved
-- author  : @Glitzy
-- created : 2026-11-27T16:49:33.258542+00:00
-- url     : https://prove2.me/theorems/ab4a8165-57ec-4f8e-bd89-d8307050e56e
-- title:
--   Lemma 4, eq. (57): scalar Berry–Esseen bounds for the information densities
-- statement:
--   This is the scalar normal approximation (57) of Lemma 4: a Berry–Esseen bound for each of the three information densities of the superposition code, uniform in the power split, the noise correlation and the superposition pair.
--
--   Let $S_1>S_2>0$ be the signal-to-noise ratios and $\rho\in[-1,1]$ the noise correlation coefficient. The noise pairs $(Z_{1,i},Z_{2,i})$, $i=1,\dots,n$, are i.i.d. centered Gaussian with variances $1/S_1$, $1/S_2$ and covariance $\rho/\sqrt{S_1S_2}$. Fix $\alpha\in(0,1)$ and deterministic vectors $u^n,v^n\in\mathbb R^n$ satisfying (48):
--
--   $$
--   \|u^n\|^2=n(1-\alpha),\qquad\|v^n\|^2=n\alpha,\qquad\langle u^n,v^n\rangle=0 .
--   $$
--
--   Put $x^n=u^n+v^n$, $Y_j^n=x^n+Z_j^n$, $s_j=\alpha+1/S_j$, and let $\varphi_n(y;t)$ be the density of $\mathcal N(0,tI_n)$ at $y\in\mathbb R^n$. The information densities (49) are
--
--   $$
--   \iota_0=\log\frac{\varphi_n(Y_1^n-u^n;s_1)}{\varphi_n(Y_1^n;1+1/S_1)},\qquad
--   \iota_1=\log\frac{\varphi_n(Y_1^n-x^n;1/S_1)}{\varphi_n(Y_1^n-u^n;s_1)},\qquad
--   \iota_2=\log\frac{\varphi_n(Y_2^n-u^n;s_2)}{\varphi_n(Y_2^n;1+1/S_2)} .
--   $$
--
--   Write $\mathsf C(x)=\tfrac12\log(1+x)$, $\mathsf V(x)=\frac{x(x+2)}{2(x+1)^2}$, $\mathsf V(x,y)=\frac{x(y+2)}{2(x+1)(y+1)}$, and
--
--   $$
--   C_0(\alpha)=\mathsf C(S_1)-\mathsf C(\alpha S_1),\quad C_1(\alpha)=\mathsf C(\alpha S_1),\quad C_2(\alpha)=\mathsf C\Big(\frac{(1-\alpha)S_2}{1+\alpha S_2}\Big),
--   $$
--
--   $$
--   V_0(\alpha)=\mathsf V(S_1)+\mathsf V(\alpha S_1)-2\mathsf V(\alpha S_1,S_1),\quad V_1(\alpha)=\mathsf V(\alpha S_1),\quad V_2(\alpha)=\mathsf V(S_2)+\mathsf V(\alpha S_2)-2\mathsf V(\alpha S_2,S_2).
--   $$
--
--   Let $\Phi$ be the standard Gaussian distribution function.
--
--   **Lemma.** There is a constant $B<\infty$, depending only on $S_1$ and $S_2$, such that for every $n\ge3$, $\alpha\in(0,1)$, $\rho\in[-1,1]$, every pair $u^n,v^n$ satisfying (48), and $j=0,1,2$,
--
--   $$
--   \sup_{t\in\mathbb R}\Big|\Pr(\iota_j\le t)-\Phi\Big(\frac{t-nC_j(\alpha)}{\sqrt{nV_j(\alpha)}}\Big)\Big|\le\frac B{\sqrt n},
--   $$
--
--   where the probability is over the noise.
--
--   The bound controls the two cloud-center tests and the marginal terms in the achievability proof at the $n^{-1/2}$ scale; its uniformity in $\alpha\in(0,1)$ is what allows a blocklength-dependent power allocation.
--
--   **Formalization Note** The statement is the second conjunct of the formal statement of Lemma 4, with the same binders: one constant $B$ serves all $n$, $\alpha$, $\rho$, $(u^n,v^n)$, $t$ and all three densities.
-- source:
--   Vincent Y. F. Tan, Second-Order Asymptotics for the Scalar Gaussian Broadcast Channel, arXiv:2611.01583v1 (3 Nov 2026), https://arxiv.org/abs/2611.01583, p. 11, Lemma 4, eq. (57), with eqs. (48), (49), (54)

import Definitions.hex_d8.hex_2d.Def_GaussianBCSecondOrder_Superposition

open MeasureTheory ProbabilityTheory Filter Topology

namespace GaussianBCSecondOrder
theorem info_density_berry_esseen (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    (∃ B : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v → ∀ t : ℝ,
        |(noiseLaw S₁ S₂ ρ n).real {z | info₀ S₁ α u v z ≤ t} -
            Phi ((t - n * C₀ S₁ α) / Real.sqrt (n * V₀ S₁ α))| ≤ B / Real.sqrt n ∧
        |(noiseLaw S₁ S₂ ρ n).real {z | info₁ S₁ α u v z ≤ t} -
            Phi ((t - n * C₁ S₁ α) / Real.sqrt (n * V₁ S₁ α))| ≤ B / Real.sqrt n ∧
        |(noiseLaw S₁ S₂ ρ n).real {z | info₂ S₂ α u v z ≤ t} -
            Phi ((t - n * C₂ S₂ α) / Real.sqrt (n * V₂ S₂ α))| ≤ B / Real.sqrt n) := by sorry
end GaussianBCSecondOrder
