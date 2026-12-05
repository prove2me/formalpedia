-- Prove2me | Theorems.hex_9b.hex_4e.Thm_GlobalTheory_LocOver_isTerm_unitary_move
-- name    : GlobalTheory.LocOver.isTerm_unitary_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:38:27.079556+00:00
-- url     : https://prove2.me/theorems/9b4efd4f-ae5b-5058-b9bb-add157797a44
-- title:
--   Loc Over: is Term unitary move
-- statement:
--   The Loc Over construction uses the is Term unitary move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTermUnitaryMoveLocalTerm.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTermUnitaryMoveLocalTerm.lean#L8-L13

import Mathlib
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermLocalTermMoveOfIsometry
import Definitions.hex_7f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermUnitaryMoveLocalTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
open GlobalTheory GlobalTheory.LocOver

theorem GlobalTheory.LocOver.isTerm_unitary_move {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E) {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
    (r : ℕ) (g : V ≃ₗ[E] V) (t : Term V M r) (hg : IsUnitary H g) (ht : H.IsTerm t) :
    H.IsTerm (GlobalTheory.LocOver.move g t) := by sorry
