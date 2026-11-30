-- Prove2me | Theorems.hex_d5.hex_71.Thm_MacMahon_winners_iff_two_triangles
-- name    : MacMahon.winners_iff_two_triangles
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:33:33.221141+00:00
-- url     : https://prove2.me/theorems/d57168ad-bdd0-5bb3-a769-673de179e1ae
-- title:
--   Mac Mahon: winners iff two triangles
-- statement:
--   The Mac Mahon construction uses the winners iff two triangles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L31-L38
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L31-L38

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.winners_iff_two_triangles (a : Inventory) :
    (∃ b : Fin 10, a = winner b) ↔
    ∃ s : Finset Label, s.card = 3 ∧ a = twoTriangles s := by sorry
