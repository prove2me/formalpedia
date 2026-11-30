-- Prove2me | Theorems.hex_50.hex_a8.Thm_PaperI_Sanity_K3_model_n
-- name    : PaperI.Sanity.K3_model_n
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:08:04.774921+00:00
-- url     : https://prove2.me/theorems/50a8365b-c917-40a2-bdc1-86b99021d74e
-- title:
--   Sanity: K3 model n
-- statement:
--   The Sanity construction uses the K3 model n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L67-L67
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L67-L67

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.K3_model_n : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).n = 3 := by sorry
