-- Prove2me | Theorems.hex_55.hex_33.Thm_MarshallHall_GeneralGrushko_exists_reduced_graph_of_minimal_null_path
-- name    : MarshallHall.GeneralGrushko.exists_reduced_graph_of_minimal_null_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:17.547126+00:00
-- url     : https://prove2.me/theorems/55331090-b8dc-57f4-b125-39451798d597
-- title:
--   General Grushko: exists reduced graph of minimal null path
-- statement:
--   The General Grushko construction uses the exists reduced graph of minimal null path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L138-L359
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L138-L359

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

theorem MarshallHall.GeneralGrushko.exists_reduced_graph_of_minimal_null_path
    {V : Type} [Fintype V] [qV : Quiver.{0, 0} V]
    [hV : HasInvolutiveReverse V]
    [hHom : ∀ a b : V, Fintype (@Quiver.Hom V qV a b)]
    {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating)
    (hconn : M.WeaklyConnected)
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1))
    {v : V} (hv : v ≠ M.base)
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      (show Symmetrify V from M.base) (show Symmetrify V from v))
    (hp : M.labeling.symmPathRead p = 1)
    (hminimal : ∀ q : @Quiver.Path (Symmetrify V)
        (@Quiver.symmetrifyQuiver V qV)
        (show Symmetrify V from M.base) (show Symmetrify V from v),
        M.labeling.symmPathRead q = 1 → ¬ q.length < p.length) :
    ∃ U : Type,
      ∃ hFU : Fintype U,
      ∃ qU : Quiver.{0, 0} U,
      ∃ hU : @HasInvolutiveReverse U qU,
      ∃ hHomU : ∀ a b : U, Fintype (@Quiver.Hom U qU a b),
        letI : Fintype U := hFU
        letI : Quiver U := qU
        letI : HasInvolutiveReverse U := hU
        letI (a b : U) : Fintype (a ⟶ b) := hHomU a b
        ∃ N : @MarkedBinaryGraph G H U _ _ qU hU n,
          Fintype.card U < Fintype.card V ∧
          @ReverseFree U qU hU ∧
          @MarkedBinaryGraph.IsGenerating n G H U _ _ qU hU N ∧
          @MarkedBinaryGraph.WeaklyConnected n G H U _ _ qU hU N ∧
          Fintype.card (@AllArrow U qU) ≤
            2 * (n + Fintype.card U - 1) := by sorry
