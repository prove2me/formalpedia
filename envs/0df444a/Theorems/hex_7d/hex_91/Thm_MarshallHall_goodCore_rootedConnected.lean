-- Prove2me | Theorems.hex_7d.hex_91.Thm_MarshallHall_goodCore_rootedConnected
-- name    : MarshallHall.goodCore_rootedConnected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:24.534364+00:00
-- url     : https://prove2.me/theorems/7d911900-6a63-566e-8c72-f3ebdb715a07
-- title:
--   Marshall Hall: good Core rooted Connected
-- statement:
--   The Marshall Hall construction uses the good Core rooted Connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Completion.lean#L90-L243
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Completion.lean#L90-L243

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

theorem MarshallHall.goodCore_rootedConnected
    (H : Subgroup (FreeGroup α))
    (A : Set (LeftCosetQuotient H)) (base : A)
    [MulAction (FreeGroup α) A]
    (word_action : ∀ (w : List (α × Bool)), coreCondition A w →
      ((FreeGroup.mk w : FreeGroup α) • base : A).1 =
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H))
    (reach : ∀ z : MulAction.orbit (FreeGroup α) base, ∃ w,
      coreCondition A w ∧
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) =
          (z.1 : A).1) :
    let O : Set A := MulAction.orbit (FreeGroup α) base
    let baseO : O := ⟨base, MulAction.mem_orbit_self base⟩
    let V := ActionCategory (FreeGroup α) O
    letI : IsFreeGroupoid V := freeActionGroupoidIsFree α O
    let P := goodSymmetricSubquiver H (fun z : O => (z.1 : A).1)
    let r : P := ActionCategory.objEquiv (FreeGroup α) O baseO
    @RootedConnected
      (WideSubquiver.toType
        (Symmetrify (IsFreeGroupoid.Generators V)) P)
      P.quiver r := by sorry
