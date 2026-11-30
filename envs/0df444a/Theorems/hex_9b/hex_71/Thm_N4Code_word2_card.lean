-- Prove2me | Theorems.hex_9b.hex_71.Thm_N4Code_word2_card
-- name    : N4Code.word2_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:25:14.275868+00:00
-- url     : https://prove2.me/theorems/9b712289-a512-5f1b-bfd9-410c6912b1be
-- title:
--   N4 Code: word2 card
-- statement:
--   The word set of blocklength 2 has cardinality 4.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L105-L109
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L105-L109

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.word2_card : (Finset.univ : Finset (Word 2)).card = 4 := by sorry
