-- Prove2me | Theorems.hex_9b.hex_56.Thm_MacMahon_cornerAt_mem
-- name    : MacMahon.cornerAt_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:45:57.191651+00:00
-- url     : https://prove2.me/theorems/9b566c3e-51ac-46cc-884d-424f3dd34bb0
-- title:
--   Mac Mahon: corner At mem
-- statement:
--   The Mac Mahon construction uses the corner At mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Incidence.lean#L9-L10
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Incidence.lean#L9-L10

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence
set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon

theorem MacMahon.cornerAt_mem : ∀ i j : Label, i ≠ j → ∀ k : Slot,
    HasCorner (i,j) (cornerAt i j k) := by sorry
