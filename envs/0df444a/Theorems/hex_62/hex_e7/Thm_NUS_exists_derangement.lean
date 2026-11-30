-- Prove2me | Theorems.hex_62.hex_e7.Thm_NUS_exists_derangement
-- name    : NUS.exists_derangement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:31:09.506912+00:00
-- url     : https://prove2.me/theorems/62e71ffe-7c67-4ebd-b649-2aa918994128
-- title:
--   NUS: exists derangement
-- statement:
--   Every finite type with at least two elements admits a fixed-point-free permutation.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Derangement.lean#L15-L25
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Derangement.lean#L15-L25

import Mathlib
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
set_option autoImplicit false
open NUS

theorem NUS.exists_derangement (α : Type*) [Fintype α] [DecidableEq α]
    (h : 2 ≤ Fintype.card α) : ∃ π : Equiv.Perm α, ∀ x, π x ≠ x := by sorry
