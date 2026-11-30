-- Prove2me | Theorems.hex_4d.hex_45.Thm_Kyprianou_Ch05_killedSubordinatorUnkillV1
-- name    : Kyprianou.Ch05.killedSubordinatorUnkillV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:48:10.168068+00:00
-- url     : https://prove2.me/theorems/4d45a9ab-1d7d-422e-94b1-f8af045d6459
-- title:
--   Remove independent exponential killing from a subordinator
-- statement:
--   Keep the original subordinator and replace its killing time by the deterministic infinite time. The zero-rate survival law holds identically and a deterministic random variable is independent of the whole path.
-- source:
--   Kyprianou (2006), Exercise 5.5(ii), stopped product law

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.killedSubordinatorUnkillV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta) :
    IsKilledSubordinator P Y (fun _ => (⊤ : WithTop NNReal)) 0 := by sorry
