-- Prove2me | Theorems.hex_72.hex_2f.Thm_P2M_N4Code_universalEqual_of_equivalent__e4715f2b7b61
-- name    : P2M_N4Code_universalEqual_of_equivalent__e4715f2b7b61
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:27.417533+00:00
-- url     : https://prove2.me/theorems/722f29f0-9188-4137-a41b-a156e538bcc0
-- title:
--   P2 M N4 Code universal Equal of equivalent  e4715f2b7b61: P2 M N4 Code universal Equal of equivalent  e4715f2b7b61
-- statement:
--   Universal equality transports across equivalent codes.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2231-L2238
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2231-L2238

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem P2M_N4Code_universalEqual_of_equivalent__e4715f2b7b61 {n : ℕ} (C₁ C₁' C₂ C₂' : Code n)
    (h1 : Equivalent C₁ C₁') (h2 : Equivalent C₂ C₂') (h : UniversalEqual C₁' C₂') :
    UniversalEqual C₁ C₂ := by sorry

alias «N4Code».«universalEqual_of_equivalent'» := P2M_N4Code_universalEqual_of_equivalent__e4715f2b7b61
