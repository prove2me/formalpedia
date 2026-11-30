-- Prove2me | Theorems.hex_93.hex_6c.Thm_reg_lang_univ
-- name    : reg_lang_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T04:30:27.420038+00:00
-- url     : https://prove2.me/theorems/936caca1-8fdd-43ae-8bcb-59d34dccc7b1
-- title:
--   reg lang univ: reg lang univ
-- statement:
--   The language `univ` is regular.
--
--   Source: https://github.com/ctchou/AutomataTheory/blob/f196548710ce1ba8e7d4aa73b1cf846248ecfcb8/AutomataTheory/Languages/RegLang.lean#L63-L70
-- source:
--   https://github.com/ctchou/AutomataTheory/blob/f196548710ce1ba8e7d4aa73b1cf846248ecfcb8/AutomataTheory/Languages/RegLang.lean#L63-L70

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

theorem reg_lang_univ [Inhabited A] :
    RegLang (univ : Set (List A)) := by sorry
