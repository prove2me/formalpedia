-- Prove2me | Theorems.hex_c0.hex_5e.Thm_MarshallHall_good_tree_path
-- name    : MarshallHall.good_tree_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:04.219415+00:00
-- url     : https://prove2.me/theorems/c05eb38f-3281-5b07-9400-231ab6df800a
-- title:
--   Marshall Hall: good tree path
-- statement:
--   The Marshall Hall construction uses the good tree path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Completion.lean#L429-L469
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Completion.lean#L429-L469

import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
set_option backward.isDefEq.respectTransparency false

theorem MarshallHall.good_tree_path
    (H : Subgroup (FreeGroup α)) {O : Type u}
    [MulAction (FreeGroup α) O]
    [IsFreeGroupoid (ActionCategory (FreeGroup α) O)]
    (q : O → LeftCosetQuotient H)
    (T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators
      (ActionCategory (FreeGroup α) O))))
    (hT : ∀ {a b} (e : a ⟶ b), e ∈ T a b →
      goodSymmetricEdge H q e)
    [Arborescence T]
    {a : T} (p : @Path (WideSubquiver.toType
      (Symmetrify (IsFreeGroupoid.Generators
        (ActionCategory (FreeGroup α) O))) T) T.quiver (root T) a) :
    leftMulEquiv H (IsFreeGroupoid.SpanningTree.homOfPath T p).val
      (q (root T).back) = q a.back := by sorry
