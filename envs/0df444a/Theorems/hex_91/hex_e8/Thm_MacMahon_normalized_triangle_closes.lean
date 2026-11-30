-- Prove2me | Theorems.hex_91.hex_e8.Thm_MacMahon_normalized_triangle_closes
-- name    : MacMahon.normalized_triangle_closes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:57:46.362038+00:00
-- url     : https://prove2.me/theorems/91e8ceb0-fc84-5978-a059-4d010d5c7ed7
-- title:
--   Mac Mahon: normalized triangle closes
-- statement:
--   Two unit edges from 0 must close to the triangle on labels 0, 1 and 2.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Classification.lean#L83-L95
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Classification.lean#L83-L95

module
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem MacMahon.normalized_triangle_closes (a : Inventory) (hz : DiagonalZero a)
    (hr : ∀ i, row a i = 2) (hs : ∀ i j, a (i,j) = a (j,i))
    (hp : ∀ b : Fin 10, 0 < ∑ p : Pair, winner b p * a p)
    (h01 : a (0,1) = 1) (h02 : a (0,2) = 1) : a (1,2) = 1 := by sorry
