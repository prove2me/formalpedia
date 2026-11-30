-- Prove2me | Theorems.hex_ae.hex_11.Thm_Kyprianou_Ch04_exercise45PoissonCutoffDifferenceV1
-- name    : Kyprianou.Ch04.exercise45PoissonCutoffDifferenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:52:44.725796+00:00
-- url     : https://prove2.me/theorems/ae1154f3-16ef-4e93-99b2-d7d134acd158
-- title:
--   exercise45PoissonCutoffDifferenceV1
-- statement:
--   A zero-time-null PRM gives the compensated intermediate band as the difference of two strict cutoff integrals.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45PoissonCutoffDifferenceV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0)
    (η ε : ℝ) (hη : 0 < η) (hηε : η < ε) (hε : ε < 1) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ᵐ ω ∂P, ∀ t : NNReal, A η t ω - A ε t ω =
      (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | η < |x| ∧ |x| ≤ ε},
        z.2 ∂(N.N ω)) - (t:ℝ)*∫ x in {x : ℝ | η < |x| ∧ |x| ≤ ε}, x ∂ν := by
  sorry
