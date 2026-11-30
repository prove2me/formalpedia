-- Prove2me | Theorems.hex_99.hex_95.Thm_RamanujanNested_rollUpN_nonneg
-- name    : RamanujanNested.rollUpN_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:17.251959+00:00
-- url     : https://prove2.me/theorems/999546af-08a9-4562-a15d-0bfb836dc261
-- title:
--   Ramanujan Nested: roll Up N nonneg
-- statement:
--   Nonnegativity, standalone and reusable. Needed explicitly (unlike the
--   `n = 2` case) since `Real.rpow` is not automatically nonneg on a negative
--   base the way `Real.sqrt` is — see the file docstring.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L61-L73
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L61-L73

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUpN_nonneg (n : ℕ) :
    ∀ (d : ℕ) (a : ℕ → ℝ) (T : ℝ), 0 ≤ T → (∀ k, 0 ≤ a k) → 0 ≤ rollUpN n a T d := by sorry
