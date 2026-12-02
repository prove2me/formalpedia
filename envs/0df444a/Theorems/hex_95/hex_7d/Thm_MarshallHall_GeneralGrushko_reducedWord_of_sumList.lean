-- Prove2me | Theorems.hex_95.hex_7d.Thm_MarshallHall_GeneralGrushko_reducedWord_of_sumList
-- name    : MarshallHall.GeneralGrushko.reducedWord_of_sumList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:12:21.271699+00:00
-- url     : https://prove2.me/theorems/957dd01e-48e7-51ec-9a2e-b1e46fb6462b
-- title:
--   General Grushko: reduced Word of sum List
-- statement:
--   The General Grushko construction uses the reduced Word of sum List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L666-L695
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L666-L695

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.reducedWord_of_sumList {u : List (Sum G H)}
    (hne : ∀ a ∈ u, a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1)
    (hchain : u.IsChain (fun a b =>
      binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b)) :
    ∃ w : Monoid.CoprodI.Word (binaryFamily G H),
      w.toList = u.map (sumToSigma (G := G) (H := H)) := by sorry
