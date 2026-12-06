-- Prove2me | Theorems.hex_be.hex_fb.Thm_PvsNP_native_work_cell_eq_sum_of_visit_deltas
-- name    : PvsNP.native_work_cell_eq_sum_of_visit_deltas
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:22:27.665594+00:00
-- url     : https://prove2.me/theorems/befbfcc6-c0c8-50b7-9a5e-c126298e3cc3
-- title:
--   A native tape cell is the sum of earlier write deltas
-- statement:
--   Fix a trajectory of a native zipper work tape and an additive tag for its symbols. If a per-step delta matches the old-to-new tag change at the scanned cell, the tag at any address and time is its initial tag plus the sum of deltas at its strictly earlier visits.
-- source:
--   Native multitape Turing machine trace verification

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.native_work_cell_eq_sum_of_visit_deltas {R : Type} [AddCommGroup R] (tag : Option ℕ → R)
    (tape : ℕ → Tape) (action : ℕ → Option (Option ℕ) × SignType) (delta : ℕ → R)
    (advanceTape : ∀ t, tape (t + 1) = (tape t).apply (action t))
    (agree : ∀ t, tag ((action t).1.getD (tape t).read) = tag (tape t).read + delta t)
    (address : ℤ) (time : ℕ) :
    let cell := fun (t : Tape) (p : ℤ) =>
      if t.head ≤ p then t.right[(p - t.head).toNat]?.getD none
      else t.left[(t.head - p - 1).toNat]?.getD none
    tag (cell (tape time) address) = tag (cell (tape 0) address) +
      ∑ s ∈ Finset.range time, if address = (tape s).head then delta s else 0 := by sorry
