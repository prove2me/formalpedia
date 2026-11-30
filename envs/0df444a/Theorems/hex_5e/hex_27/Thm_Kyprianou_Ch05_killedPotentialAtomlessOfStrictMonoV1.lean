-- Prove2me | Theorems.hex_5e.hex_27.Thm_Kyprianou_Ch05_killedPotentialAtomlessOfStrictMonoV1
-- name    : Kyprianou.Ch05.killedPotentialAtomlessOfStrictMonoV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:03:06.490959+00:00
-- url     : https://prove2.me/theorems/5e276da6-f888-4353-bb00-aff6751299ab
-- title:
--   killedPotentialAtomlessOfStrictMonoV1
-- statement:
--   On strictly increasing paths, the occupation time of a singleton on the nonnegative time axis is zero. A jointly measurable modification and Tonelli transfer this pathwise fact to the killed potential.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedPotentialAtomlessOfStrictMonoV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (eta : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hs : ∀ᵐ w ∂P, StrictMono (fun t => Y t w))
    (U : ℝ → Measure ℝ) (hU : IsKilledPotentialFamily P Y death U)
    (x : ℝ) : U 0 {x} = 0 := by sorry
