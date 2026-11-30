-- Prove2me | Theorems.hex_65.hex_67.Thm_MacMahon_usable_count_identity
-- name    : MacMahon.usable_count_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:00:07.365782+00:00
-- url     : https://prove2.me/theorems/65677d4a-81a3-5727-89e8-f584283fe7c0
-- title:
--   Mac Mahon: usable count identity
-- statement:
--   The Mac Mahon construction uses the usable count identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L11-L18
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L11-L18

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.usable_count_identity (a : Inventory) (hz : DiagonalZero a)
    (i j : Label) (hij : i ≠ j) :
    usableCount a (i,j) + row a i + col a j + a (j,i) = total a + 2*a (i,j) := by sorry
