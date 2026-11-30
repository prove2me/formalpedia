-- Prove2me | Theorems.hex_bc.hex_ac.Thm_N4Code_linP_flip35
-- name    : N4Code.linP_flip35
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:02.40123+00:00
-- url     : https://prove2.me/theorems/bcac964f-5882-5a7d-82ab-3cde0d834836
-- title:
--   N4 Code: lin P flip35
-- statement:
--   The N4 Code construction uses the lin P flip35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3744-L3759
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3744-L3759

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linP_flip35 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    linP (linearCode n3 n5 n6) (flip35 y) = linP (linearCode n3 n5 n6) y := by sorry
