-- Prove2me | Theorems.hex_b0.hex_e3.Thm_MacMahon_universal_pair_bound
-- name    : MacMahon.universal_pair_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:46.833865+00:00
-- url     : https://prove2.me/theorems/b0e30875-631a-59f3-bf21-d77334acc4a0
-- title:
--   Mac Mahon: universal pair bound
-- statement:
--   The Mac Mahon construction uses the universal pair bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L20-L25
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L20-L25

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

theorem MacMahon.universal_pair_bound (a : Inventory) (hz : DiagonalZero a) (h : Universal a)
    (i j : Label) (hij : i ≠ j) :
    row a i + col a j + a (j,i) + 8 ≤ total a + 2*a (i,j) := by sorry
