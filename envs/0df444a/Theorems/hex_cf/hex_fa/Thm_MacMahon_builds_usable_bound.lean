-- Prove2me | Theorems.hex_cf.hex_fa.Thm_MacMahon_builds_usable_bound
-- name    : MacMahon.builds_usable_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:51:25.06345+00:00
-- url     : https://prove2.me/theorems/cffad1b9-f7f2-5f82-a7d6-6681199c2bda
-- title:
--   Mac Mahon: builds usable bound
-- statement:
--   A genuine solution supplies at least eight usable physical cubes.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Counting.lean#L10-L26
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Counting.lean#L10-L26

module
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators

theorem MacMahon.builds_usable_bound (a : Inventory) (i j : Label) (hij : i ≠ j)
    (hb : Builds a (i,j)) : 8 ≤ usableCount a (i,j) := by sorry
