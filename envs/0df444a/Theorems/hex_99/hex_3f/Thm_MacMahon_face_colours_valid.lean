-- Prove2me | Theorems.hex_99.hex_3f.Thm_MacMahon_face_colours_valid
-- name    : MacMahon.face_colours_valid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:38:54.01014+00:00
-- url     : https://prove2.me/theorems/993f1e69-66e2-5cba-97e4-b02df849a3e4
-- title:
--   Mac Mahon: face colours valid
-- statement:
--   The Mac Mahon construction uses the face colours valid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L52-L54
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L52-L54

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.face_colours_valid : ∀ i j : Label, i ≠ j →
    Function.Injective (faceColours i j) ∧ ∀ f : Fin 6, faceColours i j f ≠ 0 := by sorry
