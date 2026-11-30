-- Prove2me | Theorems.hex_83.hex_13.Thm_PaperI_Sanity_star_hcl
-- name    : PaperI.Sanity.star_hcl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:06:39.939829+00:00
-- url     : https://prove2.me/theorems/83135ecd-cb0e-4c26-9775-3b8f94aaff7f
-- title:
--   Sanity: star hcl
-- statement:
--   The Sanity construction uses the star hcl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L134-L135
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L134-L135

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.star_hcl : ∀ i j : Fin 1, i ≠ j → star.Adj (eStar (Sum.inl i)) (eStar (Sum.inl j)) := by sorry
