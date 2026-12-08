-- Prove2me | Theorems.hex_c8.hex_91.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_affine_verification_upper
-- name    : LoeffenRenaud2010.Bridges.actual_finite_mean_affine_verification_upper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:27:48.924563+00:00
-- url     : https://prove2.me/theorems/c891bff6-acfa-5dfa-84c6-3f5106e32565
-- title:
--   Finite-mean affine-penalty verification upper bound
-- statement:
--   The discounted controlled generator inequality bounds each admissible dividend strategy with the original affine payoff at ruin.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_mean_affine_verification_upper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (v : ℝ → ℝ)
    (hneg : ∀ t < 0, v t=S+K*t)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (hzero : S ≤ v 0)
    (hHJB : ∀ x > 0, 1 ≤ deriv v x ∧
      LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ)) :
    ∀ x ≥ (0 : ℝ), ∀ A : ℝ≥0 → Ω → ℝ, LoeffenRenaud2010.admissible X x A →
      LoeffenRenaud2010.strategyValue X q x S K A ≤ (v x : EReal) := by
  sorry
