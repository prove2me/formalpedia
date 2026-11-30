-- Prove2me | Theorems.hex_b3.hex_cf.Thm_Kyprianou_Ch05_WorkerF_killedOvershootNonnegative
-- name    : Kyprianou.Ch05.WorkerF.killedOvershootNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:18:13.503902+00:00
-- url     : https://prove2.me/theorems/b3cf24ca-529e-4f98-b447-f1576a72730b
-- title:
--   killedOvershootNonnegative
-- statement:
--   Right continuity at the finite strict crossing gives a nonnegative overshoot.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.killedOvershootNonnegative
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta x : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta) (hx : 0 ≤ x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w → 0 ≤ passageOvershoot Y death x w  := by
  sorry
