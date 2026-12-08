-- Prove2me | Theorems.hex_70.hex_c7.Thm_LoeffenRenaud2010_Bridges_actual_global_smooth_affine_verification_upper
-- name    : LoeffenRenaud2010.Bridges.actual_global_smooth_affine_verification_upper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:00:04.761017+00:00
-- url     : https://prove2.me/theorems/70c74884-81e6-5174-be8c-1f2e8e47fd01
-- title:
--   Global smooth verification bound on the actual controlled reserve
-- statement:
--   Use a signed stopped Itô or martingale budget with affine negative exterior and exact original dividend payoff.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_global_smooth_affine_verification_upper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (w : ℝ → ℝ)
    (L : ℝ) (hL : 0 < L) (hC2 : ContDiff ℝ 2 w)
    (hN : ∀ x ≤ -L, w x = S+K*x)
    (hA : ∀ x, S+K*x ≤ w x)
    (hG : ∀ x ≥ (0 : ℝ), 1 ≤ deriv w x ∧
      X.GeneratorIntegrable w x ∧ X.generator w x ≤ q*w x) :
    ∀ x ≥ (0 : ℝ), ∀ A : ℝ≥0 → Ω → ℝ, LoeffenRenaud2010.admissible X x A →
      LoeffenRenaud2010.strategyValue X q x S K A ≤ (w x : EReal) := by
  sorry
