-- Prove2me | Theorems.hex_8d.hex_a1.Thm_Loeffen2008_Full_erlang_scale_formula
-- name    : Loeffen2008.Full.erlang_scale_formula
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:01:10.022806+00:00
-- url     : https://prove2.me/theorems/8da1faf1-f6ab-5114-99a3-19ebcf318dd0
-- title:
--   Section 6: Erlang-2 perturbed risk model scale formula
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Suppose its Laplace exponent is
--   $$\psi(u)=cu-\lambda+\frac{\lambda\alpha^2}{(\alpha+u)^2}+\frac{\sigma^2u^2}{2},\qquad u\geq0,$$
--   where $c\in\mathbb R$ and $\lambda,\alpha,\sigma>0$. Assume that the quartic polynomial
--   $$P(u)=\left(cu-\lambda-q+\frac{\sigma^2u^2}{2}\right)(\alpha+u)^2+\lambda\alpha^2$$
--   has four distinct complex roots $\theta_1,\ldots,\theta_4$, with $P(u)=(\sigma^2/2)\prod_{j=1}^4(u-\theta_j)$ for all complex $u$. Then for every $x\geq0$,
--   $$W^{(q)}(x)=\operatorname{Re}\left(\sum_{j=1}^4\frac{(\alpha+\theta_j)^2e^{\theta_j x}}{(\sigma^2/2)\prod_{k\ne j}(\theta_j-\theta_k)}\right).$$
-- source:
--   R. L. Loeffen (2008), https://arxiv.org/pdf/0811.1862, reprint p. 9, Section 6, example from Theorem 2.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.erlang_scale_formula
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (c l α σ : ℝ) (hl : 0 < l) (hα : 0 < α) (hσ : 0 < σ)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = c*u-l+l*α^2/(α+u)^2+σ^2*u^2/2)
    (θ : Fin 4 → ℂ) (hdist : Function.Injective θ)
    (hfactor : ∀ u : ℂ,
      ((c:ℂ)*u-(l:ℂ)-(q:ℂ)+(σ:ℂ)^2*u^2/2)*((α:ℂ)+u)^2 +
        (l:ℂ)*(α:ℂ)^2 =
      (σ:ℂ)^2/2 * ∏ j, (u-θ j)) :
    ∀ x : ℝ, 0 ≤ x →
      W x = (∑ j : Fin 4,
        ((α:ℂ)+θ j)^2 /
          ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k)) *
          Complex.exp (θ j*(x:ℂ))).re := by sorry
