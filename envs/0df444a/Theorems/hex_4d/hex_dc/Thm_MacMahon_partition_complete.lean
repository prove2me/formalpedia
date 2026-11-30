-- Prove2me | Theorems.hex_4d.hex_dc.Thm_MacMahon_partition_complete
-- name    : MacMahon.partition_complete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:33:43.992844+00:00
-- url     : https://prove2.me/theorems/4ddccb79-8fae-5e25-a7e7-7d1fdc94b986
-- title:
--   Mac Mahon: partition complete
-- statement:
--   The Mac Mahon construction uses the partition complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L28-L29
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L28-L29

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.partition_complete : ∀ s : Finset Label, s.card = 3 →
    ∃ b : Fin 10, twoTriangles s = winner b := by sorry
