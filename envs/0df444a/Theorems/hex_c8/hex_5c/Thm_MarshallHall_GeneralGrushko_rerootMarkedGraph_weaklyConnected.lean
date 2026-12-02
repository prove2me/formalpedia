-- Prove2me | Theorems.hex_c8.hex_5c.Thm_MarshallHall_GeneralGrushko_rerootMarkedGraph_weaklyConnected
-- name    : MarshallHall.GeneralGrushko.rerootMarkedGraph_weaklyConnected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:17.553663+00:00
-- url     : https://prove2.me/theorems/c85c1126-adca-5dc7-98b6-aee1f907ddd2
-- title:
--   General Grushko: reroot Marked Graph weakly Connected
-- statement:
--   The General Grushko construction uses the reroot Marked Graph weakly Connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L100-L108
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L100-L108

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

theorem MarshallHall.GeneralGrushko.rerootMarkedGraph_weaklyConnected {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {r : V} (t : @Quiver.Path V qV M.base r)
    (hconn : M.WeaklyConnected) :
    (rerootMarkedGraph M t).WeaklyConnected := by sorry
