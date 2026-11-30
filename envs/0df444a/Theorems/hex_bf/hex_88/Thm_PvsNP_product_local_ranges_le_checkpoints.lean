-- Prove2me | Theorems.hex_bf.hex_88.Thm_PvsNP_product_local_ranges_le_checkpoints
-- name    : PvsNP.product_local_ranges_le_checkpoints
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T23:02:21.633497+00:00
-- url     : https://prove2.me/theorems/bf88baf9-5142-4664-9598-6c49011aea26
-- title:
--   Independent local output ranges fit in the reachable checkpoint range
-- statement:
--   At each slot take a finite set of available choices and a map that observes a local output from its choice. Suppose any tuple of slot choices can be assembled into a checkpoint, and the checkpoint determines all the tuple’s local outputs. Then the product of the sizes of the local output ranges is at most the number of possible checkpoints.
-- source:
--   Original finite range accounting for delayed-randomness tape replay.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

theorem PvsNP.product_local_ranges_le_checkpoints
    {Slot Checkpoint : Type*} {Choice Piece : Slot → Type*}
    [Fintype Slot] [Finite Checkpoint] [∀ i, Finite (Choice i)]
    (output : (i : Slot) → Choice i → Piece i)
    (assemble : ((i : Slot) → Choice i) → Checkpoint)
    (observe : Checkpoint → (i : Slot) → Piece i)
    (agrees : ∀ (selection : (i : Slot) → Choice i) (i : Slot),
      observe (assemble selection) i = output i (selection i)) :
    (∏ i : Slot, Nat.card (Set.range (output i))) ≤ Nat.card Checkpoint := by sorry
