-- Prove2me | Theorems.hex_4a.hex_7c.Thm_GlobalTheory_T_isTerm_localTermMove_of_isometry
-- name    : GlobalTheory.T.isTerm_localTermMove_of_isometry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:38:04.769765+00:00
-- url     : https://prove2.me/theorems/4a7c15d9-a550-5baa-9072-916b9342cfe9
-- title:
--   T: is Term local Term Move of isometry
-- statement:
--   The T construction uses the is Term local Term Move of isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTermLocalTermMoveOfIsometryStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTermLocalTermMoveOfIsometryStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermLocalTermMoveOfIsometry
import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermLocalTermMoveOfIsometryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTerm_localTermMove_of_isometry : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ} (g : V ≃ₗ[E] V) (t : Term V M r), IsUnitary H g → H.IsTerm t → H.IsTerm (GlobalTheory.LocOver.move g t) := by sorry
