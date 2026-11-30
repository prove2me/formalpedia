-- Prove2me | Theorems.hex_54.hex_de.Thm_PaperI_Sanity_star_model_n
-- name    : PaperI.Sanity.star_model_n
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:09:14.313023+00:00
-- url     : https://prove2.me/theorems/54debb53-af62-4a1b-aebf-91416414c089
-- title:
--   Sanity: star model n
-- statement:
--   The Sanity construction uses the star model n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L146-L146
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L146-L146

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.star_model_n : (Split.ofEquiv star eStar).n = 4 := by sorry
