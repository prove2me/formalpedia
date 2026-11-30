-- Prove2me | Theorems.hex_9e.hex_8a.Thm_MacMahon_face_corner_equivalence
-- name    : MacMahon.face_corner_equivalence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:33:13.96917+00:00
-- url     : https://prove2.me/theorems/9e8a2146-a75a-5959-b807-1b63c2943204
-- title:
--   Mac Mahon: face corner equivalence
-- statement:
--   The Mac Mahon construction uses the face corner equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Geometry.lean#L132-L171
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Geometry.lean#L132-L171

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon

theorem MacMahon.face_corner_equivalence : ∀ i j : Label, i ≠ j → ∀ p : Pair, ∀ k : Slot,
    HasCorner p (cornerAt i j k) ↔ ∃ r : Fin 24, FaceFits (i,j) p k r := by sorry
