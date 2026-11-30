-- Prove2me | Theorems.hex_ac.hex_d3.Thm_Kyprianou_Ch06_WorkerC_anchoredMarkedClockRestart
-- name    : Kyprianou.Ch06.WorkerC.anchoredMarkedClockRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:07:43.602485+00:00
-- url     : https://prove2.me/theorems/acd3fe3e-a8b0-5232-a084-e36cd6179d25
-- title:
--   Anchored marked clock at a restart
-- statement:
--   Subtracting the marked clock value at a restart and adding any positive base mark gives exactly the shifted-contact count representation with subsequent positive marks.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card
open Set
open scoped NNReal
set_option autoImplicit false

/-- The anchored marked clock restarted at a contact has exactly the
subsequent marks, preceded by an arbitrary strictly positive base mark. -/

theorem Kyprianou.Ch06.WorkerC.anchoredMarkedClockRestart (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal) (hM : ∀ i, 0 < M i)
    (L : NNReal → NNReal)
    (hL : ∀ t, L t = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i)
    (u b : NNReal) (hb : 0 < b) :
    let D := {r : NNReal | 0 < r ∧ u+r ∈ C}
    let n := (C ∩ Ioc 0 u).ncard
    let V : Nat → NNReal := fun j => if j = 0 then b else M (n+j)
    (∀ j, 0 < V j) ∧ ∀ t : NNReal,
      b + (L (u+t) - L u) =
        ∑ j ∈ Finset.range ((D ∩ Ioc 0 t).ncard+1), V j := by
  sorry
