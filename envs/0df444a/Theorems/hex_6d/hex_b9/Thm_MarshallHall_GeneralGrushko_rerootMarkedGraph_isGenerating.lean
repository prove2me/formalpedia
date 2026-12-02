-- Prove2me | Theorems.hex_6d.hex_b9.Thm_MarshallHall_GeneralGrushko_rerootMarkedGraph_isGenerating
-- name    : MarshallHall.GeneralGrushko.rerootMarkedGraph_isGenerating
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:17.733441+00:00
-- url     : https://prove2.me/theorems/6db9f2fc-8a67-5df7-8b8b-9086ce654c74
-- title:
--   General Grushko: reroot Marked Graph is Generating
-- statement:
--   The General Grushko construction uses the reroot Marked Graph is Generating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L91-L98
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L91-L98

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.rerootMarkedGraph_isGenerating {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {r : V} (t : @Quiver.Path V qV M.base r)
    (ht : M.labeling.pathRead t = 1) (hgen : M.IsGenerating) :
    (rerootMarkedGraph M t).IsGenerating := by sorry
