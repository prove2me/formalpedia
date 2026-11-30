-- Prove2me | Theorems.hex_9e.hex_ac.Thm_N4Code_Z5_implies_htrue_hfalse
-- name    : N4Code.Z5_implies_htrue_hfalse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:19:36.047691+00:00
-- url     : https://prove2.me/theorems/9eac2611-075e-4ffa-a4f1-8ce3b545f95f
-- title:
--   N4 Code: Z5 implies htrue hfalse
-- statement:
--   y ∈ Z5 forces y t₁ = true, y t₂ = false.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/TwoColumn.lean#L420-L436
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/TwoColumn.lean#L420-L436

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Z5_implies_htrue_hfalse {n : ℕ} (C : Code n) (t₁ t₂ : Fin n) (htne : t₁ ≠ t₂)
    (h1 : C t₁ = col1) (h7 : C t₂ = col7) {y : Word n} (hy : Z5 C t₁ t₂ y) :
    y t₁ = true ∧ y t₂ = false := by sorry
