-- Prove2me | Theorems.hex_ac.hex_cf.Thm_OTSensitivity_Consist_transportCost_limsup_le
-- name    : OTSensitivity.Consist.transportCost_limsup_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:03:23.958286+00:00
-- url     : https://prove2.me/theorems/accfe06d-bb60-50a5-b9bb-d02d10bdd4e2
-- title:
--   Upper semicontinuity of the optimal transport cost under weak convergence with converging moments
-- statement:
--   Let $\mathsf Y$ be a Polish space with its Borel $\sigma$-algebra and let $k:\mathsf Y\times\mathsf Y\to[0,+\infty]$ be continuous with bounded separate costs: there are continuous $a_1,a_2:\mathsf Y\to[0,\infty)$ with
--
--   $$k(y,y')\le a_1(y)+a_2(y')\qquad(y,y'\in\mathsf Y).$$
--
--   Let $\alpha_N\to\alpha$ and $\beta_N\to\beta$ weakly, all probability measures, and assume
--
--   $$\int a_1\,d\alpha_N\to\int a_1\,d\alpha<\infty,\qquad \int a_2\,d\beta_N\to\int a_2\,d\beta<\infty .$$
--
--   Then, with $K$ the optimal transport cost for $k$,
--
--   $$\limsup_{N\to\infty}K(\alpha_N,\beta_N)\le K(\alpha,\beta).$$
--
--   Together with lower semicontinuity this gives $K(\alpha_N,\beta_N)\to K(\alpha,\beta)$, the stability of optimal transport costs invoked without proof in (86) of Borgonovo–Figalli–Plischke–Savaré (Villani 2009, Theorem 5.20 and its proof).
--
--   **Formalization Note** Weak convergence is `WeakConv` (test functions bounded, continuous, nonnegative); the separate-cost bound is `IsSeparateCostBound`; integrals are lower Lebesgue integrals in $[0,+\infty]$.
-- source:
--   C. Villani, Optimal Transport: Old and New (2009), Theorem 5.20 and its proof (stability of optimal transport); used in Borgonovo, Figalli, Plischke, Savaré, Global Sensitivity Analysis via Optimal Transport, Management Science 2025 (authors' manuscript of 7 March 2024), proof of Theorem 21, (86), p. 40.

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_37.hex_34.Def_OTSensitivity_Consist_Setting
import Definitions.hex_c6.hex_3a.Def_OTSensitivity_Consist_Estimation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSensitivity.Consist

theorem transportCost_limsup_le {𝒴 : Type*}
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : Continuous (Function.uncurry k))
    (a₁ a₂ : 𝒴 → ℝ≥0) (ha : IsSeparateCostBound k a₁ a₂)
    (αs βs : ℕ → Measure 𝒴) [∀ N, IsProbabilityMeasure (αs N)]
    [∀ N, IsProbabilityMeasure (βs N)]
    (α β : Measure 𝒴) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : WeakConv αs α) (hβ : WeakConv βs β)
    (h₁ : Tendsto (fun N => ∫⁻ y, (a₁ y : ℝ≥0∞) ∂(αs N)) atTop (𝓝 (∫⁻ y, (a₁ y : ℝ≥0∞) ∂α)))
    (h₁fin : ∫⁻ y, (a₁ y : ℝ≥0∞) ∂α ≠ ⊤)
    (h₂ : Tendsto (fun N => ∫⁻ y, (a₂ y : ℝ≥0∞) ∂(βs N)) atTop (𝓝 (∫⁻ y, (a₂ y : ℝ≥0∞) ∂β)))
    (h₂fin : ∫⁻ y, (a₂ y : ℝ≥0∞) ∂β ≠ ⊤) :
    limsup (fun N => RWPI.SqrtLasso.transportCost k (αs N) (βs N)) atTop ≤
      RWPI.SqrtLasso.transportCost k α β := by sorry

end OTSensitivity.Consist
