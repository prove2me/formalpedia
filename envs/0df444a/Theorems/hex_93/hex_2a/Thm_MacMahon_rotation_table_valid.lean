-- Prove2me | Theorems.hex_93.hex_2a.Thm_MacMahon_rotation_table_valid
-- name    : MacMahon.rotation_table_valid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:51:57.97627+00:00
-- url     : https://prove2.me/theorems/932ae8f6-5580-559d-a090-fe2ce6e6666f
-- title:
--   Mac Mahon: rotation table valid
-- statement:
--   The Mac Mahon construction uses the rotation table valid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L31-L34
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L31-L34

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.rotation_table_valid : ∀ n : Fin 24,
    ValidAxes (rotations n 0) (rotations n 2) (rotations n 4) ∧
    rotations n = fromAxes (rotations n 0) (rotations n 2) (rotations n 4) := by sorry
