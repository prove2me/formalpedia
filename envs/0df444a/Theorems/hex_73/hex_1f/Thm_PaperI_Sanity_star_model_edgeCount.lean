-- Prove2me | Theorems.hex_73.hex_1f.Thm_PaperI_Sanity_star_model_edgeCount
-- name    : PaperI.Sanity.star_model_edgeCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:08:32.573685+00:00
-- url     : https://prove2.me/theorems/731fe35f-574a-5138-aebf-0b834049a4f0
-- title:
--   Sanity: star model edge Count
-- statement:
--   The Sanity construction uses the star model edge Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L144-L144
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L144-L144

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.star_model_edgeCount : (Split.ofEquiv star eStar).edgeCount = 3 := by sorry
