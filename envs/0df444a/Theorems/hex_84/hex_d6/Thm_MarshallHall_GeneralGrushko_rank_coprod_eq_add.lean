-- Prove2me | Theorems.hex_84.hex_d6.Thm_MarshallHall_GeneralGrushko_rank_coprod_eq_add
-- name    : MarshallHall.GeneralGrushko.rank_coprod_eq_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:24.748065+00:00
-- url     : https://prove2.me/theorems/84d6e45b-5dc0-5e5e-be1f-9f3611e396a5
-- title:
--   General Grushko: rank coprod eq add
-- statement:
--   The General Grushko construction uses the rank coprod eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L441-L446
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L441-L446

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

theorem MarshallHall.GeneralGrushko.rank_coprod_eq_add
    [Group.FG G] [Group.FG H] :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H := by sorry
