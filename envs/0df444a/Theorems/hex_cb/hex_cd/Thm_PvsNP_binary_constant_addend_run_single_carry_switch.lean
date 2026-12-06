-- Prove2me | Theorems.hex_cb.hex_cd.Thm_PvsNP_binary_constant_addend_run_single_carry_switch
-- name    : PvsNP.binary_constant_addend_run_single_carry_switch
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:01.41591+00:00
-- url     : https://prove2.me/theorems/cbcd8671-a4af-5f47-8e3d-34ea781d1262
-- title:
--   A constant run of addend bits has at most one carry switch
-- statement:
--   In least-significant-bit-first binary addition, consider adding a repeated constant bit with the opposite incoming carry. Each opposite input bit preserves the carry and flips the digit. The first input bit equal to the constant switches the carry and subsequent digits agree with the input. An input consisting entirely of opposite bits preserves the opposite carry throughout.
-- source:
--   Exact binary carry decomposition used for deterministic shifted boundary equality.

import Mathlib

theorem PvsNP.binary_constant_addend_run_single_carry_switch (digit : Bool) (steps : ℕ) (rest : List Bool) :
    let layer := fun (input : Bool) (tail : Bool → Bool × List Bool) (carry : Bool) =>
      if carry = digit then
        let result := tail carry
        (result.1, input :: result.2)
      else
        let result := tail input
        (result.1, (!input) :: result.2)
    let run := fun inputs : List Bool => inputs.foldr layer (fun carry => (carry, []))
    run (List.replicate steps (!digit) ++ digit :: rest) (!digit) =
      (digit, List.replicate steps digit ++ (!digit) :: rest) ∧
    run (List.replicate steps (!digit)) (!digit) =
      ((!digit), List.replicate steps digit) := by sorry
