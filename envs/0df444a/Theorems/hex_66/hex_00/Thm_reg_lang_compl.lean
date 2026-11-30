-- Prove2me | Theorems.hex_66.hex_00.Thm_reg_lang_compl
-- name    : reg_lang_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T04:18:21.003871+00:00
-- url     : https://prove2.me/theorems/66001f06-36b0-4ba5-8297-574bbe347db1
-- title:
--   reg lang compl: reg lang compl
-- statement:
--   Regular languages are closed under complementation.
--
--   Source: https://github.com/ctchou/AutomataTheory/blob/f196548710ce1ba8e7d4aa73b1cf846248ecfcb8/AutomataTheory/Languages/RegLang.lean#L143-L148
-- source:
--   https://github.com/ctchou/AutomataTheory/blob/f196548710ce1ba8e7d4aa73b1cf846248ecfcb8/AutomataTheory/Languages/RegLang.lean#L143-L148

import Definitions.hex_ba.hex_ca.Def_AutomataTheory_Automata_Sum
import Definitions.hex_18.hex_2a.Def_AutomataTheory_Automata_Prod
import Definitions.hex_9d.hex_3b.Def_AutomataTheory_Automata_PSet
import Definitions.hex_9a.hex_e2.Def_AutomataTheory_Automata_Concat
import Definitions.hex_32.hex_7f.Def_AutomataTheory_Automata_Loop
import Definitions.hex_f0.hex_91.Def_AutomataTheory_Automata_Congr
import Definitions.hex_ef.hex_15.Def_AutomataTheory_Languages_RegLang
set_option autoImplicit true
open Function Set Filter Sum Stream'
open scoped Computability
attribute [local implicit_reducible] Stream'
open Classical
variable {A : Type}

theorem reg_lang_compl [Inhabited A] {L : Set (List A)}
    (h : RegLang L) : RegLang Lᶜ := by sorry
