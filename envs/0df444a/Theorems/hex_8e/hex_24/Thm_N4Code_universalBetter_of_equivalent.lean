-- Prove2me | Theorems.hex_8e.hex_24.Thm_N4Code_universalBetter_of_equivalent
-- name    : N4Code.universalBetter_of_equivalent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:24.045813+00:00
-- url     : https://prove2.me/theorems/8e24fa7a-058d-4715-ba41-ed64954efb27
-- title:
--   N4 Code: universal Better of equivalent
-- statement:
--   Universal domination transports across equivalent codes.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2221-L2228
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2221-L2228

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.universalBetter_of_equivalent {n : ℕ} (C₁ C₁' C₂ C₂' : Code n)
    (h1 : Equivalent C₁ C₁') (h2 : Equivalent C₂ C₂') (h : UniversalBetter C₁' C₂') :
    UniversalBetter C₁ C₂ := by sorry
