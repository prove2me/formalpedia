-- Prove2me | Theorems.hex_8c.hex_66.Thm_N4Code_universalEqual_of_dCode_eq
-- name    : N4Code.universalEqual_of_dCode_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:12.610547+00:00
-- url     : https://prove2.me/theorems/8c66ad04-6a6a-4bcf-a51d-143533a132c4
-- title:
--   N4 Code: universal Equal of d Code eq
-- statement:
--   Equal `dCode` functions give equal `λ` at every crossover probability.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L714-L722
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L714-L722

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

theorem N4Code.universalEqual_of_dCode_eq {n : ℕ} {C D : Code n}
    (h : ∀ y : Word n, dCode C y = dCode D y) :
    UniversalEqual C D := by sorry
