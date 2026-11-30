-- Prove2me | Theorems.hex_6b.hex_2b.Thm_Kyprianou_Ch05_killedPotentialRestrictedPositiveOfStrictMonoV1
-- name    : Kyprianou.Ch05.killedPotentialRestrictedPositiveOfStrictMonoV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:50:27.005876+00:00
-- url     : https://prove2.me/theorems/6b2bd0e3-616f-40ab-bfef-43c31ea0b1cd
-- title:
--   killedPotentialRestrictedPositiveOfStrictMonoV1
-- statement:
--   At every strictly positive time, a strictly increasing path started at zero lies in the positive half-line almost surely. The initial time has zero Lebesgue mass, so the potential charges no nonpositive values.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedPotentialRestrictedPositiveOfStrictMonoV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hStrict : ∀ᵐ w ∂P, StrictMono (fun t : NNReal => Y t w))
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    (U 0).restrict (Ioi 0) = U 0 := by sorry
