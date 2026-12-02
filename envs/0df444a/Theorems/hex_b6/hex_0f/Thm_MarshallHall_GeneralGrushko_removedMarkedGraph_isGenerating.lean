-- Prove2me | Theorems.hex_b6.hex_0f.Thm_MarshallHall_GeneralGrushko_removedMarkedGraph_isGenerating
-- name    : MarshallHall.GeneralGrushko.removedMarkedGraph_isGenerating
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:26:54.004466+00:00
-- url     : https://prove2.me/theorems/b60fa9d0-ce5c-5e02-a652-c7cdb0662396
-- title:
--   General Grushko: removed Marked Graph is Generating
-- statement:
--   The General Grushko construction uses the removed Marked Graph is Generating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L1113-L1128
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L1113-L1128

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.removedMarkedGraph_isGenerating {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {v : V} (hbase : M.base ≠ v)
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex M.labeling v color)
    (hM : M.IsGenerating) :
    @MarkedBinaryGraph.IsGenerating n G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
      (removedMarkedGraph M hbase e₀ ha hn color hmono) := by sorry
