-- Prove2me | Theorems.hex_5a.hex_a7.Thm_RamanujanNested_truncRadicalN_bounded
-- name    : RamanujanNested.truncRadicalN_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:58:55.978079+00:00
-- url     : https://prove2.me/theorems/5aa7505b-7829-4af5-b181-7393d7d77f17
-- title:
--   Ramanujan Nested: trunc Radical N bounded
-- statement:
--   Specialized to the canonical seed `T = 1`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L135-L139
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L135-L139

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.truncRadicalN_bounded {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (hA : 0 ≤ A)
    (a : ℕ → ℝ) (ha_nonneg : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ A) (d : ℕ) :
    ∃ r : ℝ, 0 ≤ rollUpN n a 1 d ∧ rollUpN n a 1 d ≤ r := by sorry
