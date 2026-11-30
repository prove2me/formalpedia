-- Prove2me | Theorems.hex_d4.hex_eb.Thm_PaperI_Sanity_star_hind
-- name    : PaperI.Sanity.star_hind
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:06:26.740276+00:00
-- url     : https://prove2.me/theorems/d4ebd2b1-6d8c-593c-a848-31f1f4f80fe2
-- title:
--   Sanity: star hind
-- statement:
--   The Sanity construction uses the star hind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L137-L138
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L137-L138

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.star_hind : ∀ a b : Fin 3, ¬ star.Adj (eStar (Sum.inr a)) (eStar (Sum.inr b)) := by sorry
