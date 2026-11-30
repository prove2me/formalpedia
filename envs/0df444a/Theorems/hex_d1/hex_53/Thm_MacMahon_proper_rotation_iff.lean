-- Prove2me | Theorems.hex_d1.hex_53.Thm_MacMahon_proper_rotation_iff
-- name    : MacMahon.proper_rotation_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:27:46.60338+00:00
-- url     : https://prove2.me/theorems/d1535b00-6b54-5be3-bd14-9b837f62ed1f
-- title:
--   Mac Mahon: proper rotation iff
-- statement:
--   The Mac Mahon construction uses the proper rotation iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L39-L45
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L39-L45

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.proper_rotation_iff (r : Fin 6 → Fin 6) :
    ProperRotation r ↔ ∃ n : Fin 24, r = rotations n := by sorry
