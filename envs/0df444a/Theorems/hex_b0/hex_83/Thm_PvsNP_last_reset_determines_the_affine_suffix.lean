-- Prove2me | Theorems.hex_b0.hex_83.Thm_PvsNP_last_reset_determines_the_affine_suffix
-- name    : PvsNP.last_reset_determines_the_affine_suffix
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:01.268205+00:00
-- url     : https://prove2.me/theorems/b08357eb-de8b-5e21-9a77-50b4d4177b18
-- title:
--   The last reset determines the additive suffix of a two-state execution
-- statement:
--   Each instruction either adds its value to the previous state or resets the state to that value. If there is no reset, the result is the starting state plus all values. Otherwise the last reset exists, its suffix contains only additions, and the result is the reset value plus the suffix sum.
-- source:
--   Last-reset decomposition for independently ordered deterministic two-state Boolean programs.

import Mathlib

theorem PvsNP.last_reset_determines_the_affine_suffix {R : Type} [AddCommMonoid R] (instructions : List (Bool × R)) (start : R) :
    let step := fun (state : R) (instruction : Bool × R) =>
      if instruction.1 then state + instruction.2 else instruction.2
    ((∀ item ∈ instructions, item.1 = true) ∧
      instructions.foldl step start = start + (instructions.map Prod.snd).sum) ∨
    (∃ before after : List (Bool × R), ∃ base : R,
      instructions = before ++ (false, base) :: after ∧
        (∀ item ∈ after, item.1 = true) ∧
        instructions.foldl step start = base + (after.map Prod.snd).sum) := by sorry
