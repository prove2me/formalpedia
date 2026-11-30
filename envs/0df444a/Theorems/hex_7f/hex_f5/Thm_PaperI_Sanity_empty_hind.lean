-- Prove2me | Theorems.hex_7f.hex_f5.Thm_PaperI_Sanity_empty_hind
-- name    : PaperI.Sanity.empty_hind
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:07:08.999673+00:00
-- url     : https://prove2.me/theorems/7ff5e7fb-0127-4f3b-86e9-1cfa5c72a226
-- title:
--   Sanity: empty hind
-- statement:
--   The Sanity construction uses the empty hind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L176-L177
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L176-L177

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.empty_hind : ∀ a b : Fin 2,
    ¬ (⊥ : SimpleGraph (Fin 2)).Adj (eEmpty (Sum.inr a)) (eEmpty (Sum.inr b)) := by sorry
