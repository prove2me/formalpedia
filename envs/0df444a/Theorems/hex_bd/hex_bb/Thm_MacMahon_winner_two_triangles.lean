-- Prove2me | Theorems.hex_bd.hex_bb.Thm_MacMahon_winner_two_triangles
-- name    : MacMahon.winner_two_triangles
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:33:29.078135+00:00
-- url     : https://prove2.me/theorems/bdbb13a4-6299-5cfb-a68a-44acbe572a4a
-- title:
--   Mac Mahon: winner two triangles
-- statement:
--   The Mac Mahon construction uses the winner two triangles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L24-L26
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L24-L26

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.winner_two_triangles : ∀ b : Fin 10,
    (triple b).card = 3 ∧ winner b = twoTriangles (triple b) := by sorry
