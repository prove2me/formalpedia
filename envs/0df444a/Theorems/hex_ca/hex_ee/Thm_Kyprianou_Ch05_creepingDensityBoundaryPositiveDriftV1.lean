-- Prove2me | Theorems.hex_ca.hex_ee.Thm_Kyprianou_Ch05_creepingDensityBoundaryPositiveDriftV1
-- name    : Kyprianou.Ch05.creepingDensityBoundaryPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:08:38.038827+00:00
-- url     : https://prove2.me/theorems/caee95e4-0491-55d0-8e6c-267a71e68486
-- title:
--   creepingDensityBoundaryPositiveDriftV1
-- statement:
--   For positive drift, the occupation identity gives domination by Lebesgue measure divided by drift. The mass-balance bound implies the near-zero limit one; the marked regeneration inequalities then give positivity and continuity. Apply the general density-boundary theorem.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.creepingDensityBoundaryPositiveDriftV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y Yleft : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (eta d : ℝ)
    (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hd : 0 < d)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 0 < u x) ∧
      (U 0).restrict (Ioi 0) = ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (u x)) ∧
      (∀ x : ℝ, 0 < x → creepingProbability P Y death x = d * u x) ∧
      Tendsto u (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (1/d)) := by sorry
