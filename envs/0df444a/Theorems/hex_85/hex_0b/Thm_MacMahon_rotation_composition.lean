-- Prove2me | Theorems.hex_85.hex_0b.Thm_MacMahon_rotation_composition
-- name    : MacMahon.rotation_composition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:12:13.417202+00:00
-- url     : https://prove2.me/theorems/850b960b-7376-5a26-a634-bb6ef813d3bc
-- title:
--   Mac Mahon: rotation composition
-- statement:
--   The Mac Mahon construction uses the rotation composition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L64-L65
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L64-L65

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.rotation_composition : ∀ r s : Fin 24, ∃ t : Fin 24,
    ∀ f : Fin 6, rotations t f = rotations r (rotations s f) := by sorry
