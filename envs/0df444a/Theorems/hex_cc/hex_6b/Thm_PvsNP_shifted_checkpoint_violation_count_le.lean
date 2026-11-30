-- Prove2me | Theorems.hex_cc.hex_6b.Thm_PvsNP_shifted_checkpoint_violation_count_le
-- name    : PvsNP.shifted_checkpoint_violation_count_le
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T01:41:53.413952+00:00
-- url     : https://prove2.me/theorems/cc6b1a10-29d1-45cc-8e5a-df4accdf2281
-- title:
--   Checkpoint shifts give a lower bound on the total count of violations
-- statement:
--   Suppose each residue modulo a given width is represented by a violating checkpoint in at least a given number of worlds. Summing the number of violating checkpoints over all worlds gives at least the width times that number.
-- source:
--   Finite support accounting for succinct history updates.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic

set_option autoImplicit false

theorem PvsNP.shifted_checkpoint_violation_count_le {World : Type} (worlds : Finset World)
    (violations : World → Finset ℕ) (width gain : ℕ)
    (byShift : ∀ shift ∈ Finset.range width, gain ≤
      (worlds.filter fun w => shift ∈ (violations w).image (fun p => p % width)).card) :
    width * gain ≤ ∑ w ∈ worlds, (violations w).card := by sorry
