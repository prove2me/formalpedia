-- Prove2me | Theorems.hex_b1.hex_cc.Thm_PaperI_Sanity_K3_model_nu3star
-- name    : PaperI.Sanity.K3_model_nu3star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:08:43.599341+00:00
-- url     : https://prove2.me/theorems/b1cc1d35-fa55-4829-b97f-35b20841e780
-- title:
--   Sanity: K3 model nu3star
-- statement:
--   The Sanity construction uses the K3 model nu3star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L102-L103
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L102-L103

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.K3_model_nu3star : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).nu3star = 1 := by sorry
