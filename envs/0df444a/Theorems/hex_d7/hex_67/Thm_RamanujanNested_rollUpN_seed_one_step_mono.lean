-- Prove2me | Theorems.hex_d7.hex_67.Thm_RamanujanNested_rollUpN_seed_one_step_mono
-- name    : RamanujanNested.rollUpN_seed_one_step_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:22.721667+00:00
-- url     : https://prove2.me/theorems/d767f9f8-a482-42a0-947c-09c31bd3d9ff
-- title:
--   Ramanujan Nested: roll Up N seed one step mono
-- statement:
--   **Monotonicity, general root order.** Adding one more layer never decreases
--   the value (canonical seed `1`), provided every coefficient is nonnegative —
--   same structure as `rollUp_seed_one_step_mono` (`Monotone.lean`), with
--   `Real.rpow_le_rpow` in place of `Real.sqrt_le_sqrt` and `Real.one_rpow` in
--   place of `Real.sqrt_one`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L146-L175
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L146-L175

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUpN_seed_one_step_mono (n : ℕ) :
    ∀ (N : ℕ) (a : ℕ → ℝ), (∀ k, 0 ≤ a k) →
      rollUpN n a 1 N ≤ rollUpN n a 1 (N + 1) := by sorry
