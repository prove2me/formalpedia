-- Prove2me | Theorems.hex_78.hex_cd.Thm_MacMahon_card_variety
-- name    : MacMahon.card_variety
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:44:44.185771+00:00
-- url     : https://prove2.me/theorems/78cda926-3423-59ae-8ab9-1800a259e4b0
-- title:
--   Mac Mahon: card variety
-- statement:
--   The Mac Mahon construction uses the card variety property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Colourings.lean#L47-L47
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Colourings.lean#L47-L47

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
set_option autoImplicit true
@[expose] public section
public section
open MacMahon

theorem MacMahon.card_variety : Fintype.card Variety = 30 := by sorry
