-- Prove2me | Theorems.hex_63.hex_ef.Thm_MacMahon_physical_iff_two_triangles
-- name    : MacMahon.physical_iff_two_triangles
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:51:34.56834+00:00
-- url     : https://prove2.me/theorems/63ef30a5-dbc6-5618-9392-d157e8a22517
-- title:
--   Mac Mahon: physical iff two triangles
-- statement:
--   The structural form of the classification: two disjoint triangles.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Theorems.lean#L56-L59
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Theorems.lean#L56-L59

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

theorem MacMahon.physical_iff_two_triangles (a : Inventory) (hz : DiagonalZero a)
    (ht : total a = 12) : PhysicalUniversal a ↔
    ∃ s : Finset Label, s.card = 3 ∧ a = twoTriangles s := by sorry
