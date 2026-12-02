-- Prove2me | Theorems.hex_7b.hex_08.Thm_MarshallHall_GeneralGrushko_ordinaryPathOfSymm_read
-- name    : MarshallHall.GeneralGrushko.ordinaryPathOfSymm_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:17.514413+00:00
-- url     : https://prove2.me/theorems/7b089620-64dd-5de0-8dc8-2345b7de716e
-- title:
--   General Grushko: ordinary Path Of Symm read
-- statement:
--   The General Grushko construction uses the ordinary Path Of Symm read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L45-L64
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L45-L64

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

theorem MarshallHall.GeneralGrushko.ordinaryPathOfSymm_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) a b) :
    L.pathRead (ordinaryPathOfSymm p) = L.symmPathRead p := by sorry
