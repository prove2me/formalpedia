-- Prove2me | Theorems.hex_c6.hex_f8.Thm_N4Code_wordTransform_refl_inv_eq
-- name    : N4Code.wordTransform_refl_inv_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:06.39916+00:00
-- url     : https://prove2.me/theorems/c6f80e46-5d3b-5e01-a320-536910e34c73
-- title:
--   N4 Code: word Transform refl inv eq
-- statement:
--   `wordTransform` with the identity permutation agrees with its inverse.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1745-L1748
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1745-L1748

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.wordTransform_refl_inv_eq {n : ℕ} (f : Fin n → Bool) :
    wordTransformInv (Equiv.refl (Fin n)) f = wordTransform (Equiv.refl (Fin n)) f := by sorry
