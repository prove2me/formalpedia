-- Prove2me | Theorems.hex_95.hex_e0.Thm_MacMahon_exposed_face_rule
-- name    : MacMahon.exposed_face_rule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:36:05.441133+00:00
-- url     : https://prove2.me/theorems/95e0b8eb-5861-5fd9-8c32-cbbc7189aa93
-- title:
--   Mac Mahon: exposed face rule
-- statement:
--   The three outward faces at each of the eight binary cube positions.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L68-L69
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L68-L69

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.exposed_face_rule : ∀ k : Slot, ∀ d : Fin 3,
    (exposedFaces k d).val = 2*d.val + (k.val / 2^(2-d.val)) % 2 := by sorry
