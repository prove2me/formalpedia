-- Prove2me | Theorems.hex_d1.hex_47.Thm_Furedi_ncard_comap_le_turanNumber
-- name    : Furedi.ncard_comap_le_turanNumber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:11.346403+00:00
-- url     : https://prove2.me/theorems/d1476164-0452-5b86-aeff-d21ec7c0ad07
-- title:
--   Furedi: ncard comap le turan Number
-- statement:
--   The Furedi construction uses the ncard comap le turan Number property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L201-L210
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L201-L210

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem Furedi.ncard_comap_le_turanNumber {p : ℕ} (f : V → Fin p) :
    ((⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤ (SimpleGraph.turanGraph (card V) p).edgeFinset.card := by sorry
