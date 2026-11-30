-- Prove2me | Theorems.hex_7e.hex_7b.Thm_PvsNP_linear_mask_shift_fiber_card
-- name    : PvsNP.linear_mask_shift_fiber_card
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T03:14:12.446591+00:00
-- url     : https://prove2.me/theorems/7e7b339b-6805-51a1-9328-ac1ee6585fc2
-- title:
--   Linear masks have equal fibers for shifts in the same image coset
-- statement:
--   For an additive homomorphism with finite domain, two output shifts differing by an image element have equally many inputs mapping to each observed output after shifting.
-- source:
--   Finite masking step for the noise quotient of a linear sketch.

import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

theorem PvsNP.linear_mask_shift_fiber_card {Input Output : Type}
    [AddGroup Input] [AddGroup Output] [Fintype Input] [DecidableEq Output]
    (mask : Input →+ Output) (first second observed : Output)
    (translation : Input) (offset : mask translation + second = first) :
    (Finset.univ.filter (fun x : Input => mask x + first = observed)).card =
      (Finset.univ.filter (fun x : Input => mask x + second = observed)).card := by sorry
