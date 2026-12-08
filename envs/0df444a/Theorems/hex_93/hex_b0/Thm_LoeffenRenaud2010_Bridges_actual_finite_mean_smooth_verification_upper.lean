-- Prove2me | Theorems.hex_93.hex_b0.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_smooth_verification_upper
-- name    : LoeffenRenaud2010.Bridges.actual_finite_mean_smooth_verification_upper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:59:46.561758+00:00
-- url     : https://prove2.me/theorems/93b0a56f-023e-552c-b64d-93f1e70cc189
-- title:
--   Smooth candidate upper bound for each actual affine-penalty dividend strategy
-- statement:
--   The stopped original-law cash plus terminal bound under a smooth positive-reserve generator inequality.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_mean_smooth_verification_upper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (w : ℝ → ℝ)
    (η : ℝ) (hη : 0 < η) (hC : Continuous w)
    (hC2 : ContDiffOn ℝ 2 w (Ioi (-η)))
    (hA : ∀ x, S+K*x ≤ w x)
    (hG : ∀ x ≥ (0 : ℝ), 1 ≤ deriv w x ∧
      X.GeneratorIntegrable w x ∧ X.generator w x ≤ q*w x) :
    ∀ x ≥ (0 : ℝ), ∀ A : ℝ≥0 → Ω → ℝ, LoeffenRenaud2010.admissible X x A →
      LoeffenRenaud2010.strategyValue X q x S K A ≤ (w x : EReal) := by
  sorry
