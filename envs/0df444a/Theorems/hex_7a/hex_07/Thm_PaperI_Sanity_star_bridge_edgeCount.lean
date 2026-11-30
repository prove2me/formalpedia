-- Prove2me | Theorems.hex_7a.hex_07.Thm_PaperI_Sanity_star_bridge_edgeCount
-- name    : PaperI.Sanity.star_bridge_edgeCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:08:40.184262+00:00
-- url     : https://prove2.me/theorems/7a077dc4-3abc-537b-8545-4955f862a460
-- title:
--   Sanity: star bridge edge Count
-- statement:
--   The Sanity construction uses the star bridge edge Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L148-L150
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L148-L150

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.star_bridge_edgeCount :
    (Split.ofEquiv star eStar).edgeCount = star.edgeFinset.card := by sorry
