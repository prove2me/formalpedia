-- Prove2me | Theorems.hex_a9.hex_10.Thm_Kyprianou_Ch06_WorkerC_monotoneInverseResidualRestart
-- name    : Kyprianou.Ch06.WorkerC.monotoneInverseResidualRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:37:48.768887+00:00
-- url     : https://prove2.me/theorems/a910a7c9-f17b-5dfd-9d60-1d6bc765497e
-- title:
--   Monotone inverse restart retains the residual clock at a jump
-- statement:
--   For any nondecreasing clock, after a finite inverse at level s, the finite inverse increment at s+r equals the inverse at r of the shifted clock minus s. No continuity or equality of the clock at the inverse is needed.
-- source:
--   Kyprianou (2006), Definition 6.1, inverse of marked local time.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.monotoneInverseResidualRestart {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω)
    (hmono : Monotone (fun t => L t w))
    (s u : NNReal) (hu : inverseLocalTime L s w = (u : WithTop NNReal)) :
    ∀ r v : NNReal, inverseLocalTime L (s + r) w = (v : WithTop NNReal) →
        u ≤ v ∧ inverseLocalTime (fun t z => L (u + t) z - s) r w =
          (v - u : NNReal) := by
  sorry
