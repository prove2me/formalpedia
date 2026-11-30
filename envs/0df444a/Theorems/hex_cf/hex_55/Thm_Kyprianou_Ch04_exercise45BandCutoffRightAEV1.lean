-- Prove2me | Theorems.hex_cf.hex_55.Thm_Kyprianou_Ch04_exercise45BandCutoffRightAEV1
-- name    : Kyprianou.Ch04.exercise45BandCutoffRightAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:18:30.844567+00:00
-- url     : https://prove2.me/theorems/cf55846b-1c9b-5593-88ce-14310f644efc
-- title:
--   exercise45BandCutoffRightAEV1
-- statement:
--   On each compact time window the compensated band is almost surely right continuous in every positive cutoff.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45BandCutoffRightAEV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ T : NNReal, ∀ᵐ w ∂P, ∀ a : ℝ, 0 < a → a < 1 → ∀ t ≤ T,
      ContinuousWithinAt (fun e => A e t w) (Ici a) a := by
  sorry
