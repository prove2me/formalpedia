-- Prove2me | Theorems.hex_c0.hex_74.Thm_MarshallHall_GeneralGrushko_hasSafeNullFold_of_hasGeometricallySimpleNullPath
-- name    : MarshallHall.GeneralGrushko.hasSafeNullFold_of_hasGeometricallySimpleNullPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:44.494974+00:00
-- url     : https://prove2.me/theorems/c074e08c-16d3-5a57-bad0-ca154e6f6539
-- title:
--   General Grushko: has Safe Null Fold of has Geometrically Simple Null Path
-- statement:
--   The General Grushko construction uses the has Safe Null Fold of has Geometrically Simple Null Path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReductionChain.lean#L77-L94
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReductionChain.lean#L77-L94

import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.hasSafeNullFold_of_hasGeometricallySimpleNullPath
    (hsimple : HasGeometricallySimpleNullPath (G := G) (H := H)) :
    HasSafeNullFold (G := G) (H := H) := by sorry
