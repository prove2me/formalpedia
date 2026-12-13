-- Prove2me | Theorems.hex_aa.hex_99.Thm_RefractedLevy2010_Bridges_classicalOvershoot
-- name    : RefractedLevy2010.Bridges.classicalOvershoot
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:31:54.679006+00:00
-- url     : https://prove2.me/theorems/aa998c77-e7ee-5013-9126-50fef50855d7
-- title:
--   Classical discounted overshoot and undershoot before upper passage
-- statement:
--   In the exact Appendix model, identify the payoff at strict downward ruin before upper passage with the physical negative-jump compensator integrated against the proved killed occupation density. Keep the bounded variation or zero joint creeping reward condition.
-- source:
--   Kyprianou and Loeffen (2010), Appendix, equation (10.27).

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.classicalOvershoot
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) :
    ∀ x ∈ Icc 0 a, ∀ f g : ℝ → ℝ,
      Measurable f → Measurable g →
      (∀ y, 0 ≤ f y ∧ 0 ≤ g y) →
      (∃ M : ℝ, ∀ y, f y ≤ M ∧ g y ≤ M) →
      (X.BoundedVariation ∨ f 0 * g 0 = 0) →
      let U := baseProcess X x
      (∫ ω, if lower U 0 ω < upper U a ω then
        Real.exp (-q*(lower U 0 ω).toReal) *
          f (U (lower U 0 ω).toNNReal ω) *
          g (leftValue U (lower U 0 ω).toNNReal ω) else 0 ∂P) =
        ∫ y in Icc 0 a, (∫ s in Iio (-y), f (y+s) * g y ∂X.ν) *
          baseDensity W a x y := by sorry
