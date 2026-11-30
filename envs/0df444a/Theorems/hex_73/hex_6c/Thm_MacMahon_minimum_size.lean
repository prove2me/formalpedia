-- Prove2me | Theorems.hex_73.hex_6c.Thm_MacMahon_minimum_size
-- name    : MacMahon.minimum_size
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:51:39.023229+00:00
-- url     : https://prove2.me/theorems/736c8774-e0a4-539c-8171-b1657497a93a
-- title:
--   Mac Mahon: minimum size
-- statement:
--   The Mac Mahon construction uses the minimum size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Theorems.lean#L70-L76
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Theorems.lean#L70-L76

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
set_option autoImplicit true
@[expose] public section
public section
open MacMahon

theorem MacMahon.minimum_size : IsLeast
    {n : ℕ | ∃ a : Inventory, DiagonalZero a ∧ PhysicalUniversal a ∧ total a = n} 12 := by sorry
