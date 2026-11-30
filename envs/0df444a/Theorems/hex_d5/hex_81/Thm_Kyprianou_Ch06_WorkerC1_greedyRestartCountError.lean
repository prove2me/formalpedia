-- Prove2me | Theorems.hex_d5.hex_81.Thm_Kyprianou_Ch06_WorkerC1_greedyRestartCountError
-- name    : Kyprianou.Ch06.WorkerC1.greedyRestartCountError
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:06:43.547611+00:00
-- url     : https://prove2.me/theorems/d581ae07-11f0-554b-b864-60aee3b21698
-- title:
--   Greedy mesh count restart error at most one epoch
-- statement:
--   For two greedy meshes iterating a common monotone successor, one starting no later than the restart time and the other starting exactly at it, the latter count to any subsequent horizon exceeds the original count increment by at most one.
-- source:
--   Regenerative local-time delayed mesh restart.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.greedyRestartCountError
    (R : WithTop NNReal → WithTop NNReal) (hR : Monotone R)
    (x y : Nat → WithTop NNReal)
    (hx : ∀ i, x (i+1) = R (x i))
    (hy : ∀ i, y (i+1) = R (y i))
    (s t : NNReal) (hst : s ≤ t) (hx0 : x 0 ≤ (s : WithTop NNReal))
    (hy0 : y 0 = (s : WithTop NNReal))
    (N M : NNReal → Nat)
    (hN : ∀ (u : NNReal) (i : Nat), x i ≤ (u : WithTop NNReal) ↔ i < N u)
    (hM : ∀ (u : NNReal) (i : Nat), y i ≤ (u : WithTop NNReal) ↔ i < M u) :
    N t - N s ≤ M t ∧ M t ≤ N t - N s + 1 := by
  sorry
