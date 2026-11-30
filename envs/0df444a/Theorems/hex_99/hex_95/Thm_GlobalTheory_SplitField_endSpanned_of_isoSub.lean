-- Prove2me | Theorems.hex_99.hex_95.Thm_GlobalTheory_SplitField_endSpanned_of_isoSub
-- name    : GlobalTheory.SplitField.endSpanned_of_isoSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:57:25.10926+00:00
-- url     : https://prove2.me/theorems/99954d1a-7643-5a22-8a22-4a62843e5789
-- title:
--   Split Field: end Spanned of iso Sub
-- statement:
--   The Split Field construction uses the end Spanned of iso Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L170-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L170-L208

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.endSpanned_of_isoSub {Γ L : Type} [Group Γ] [Field L] {a : ℕ} (τ : Γ →* GL (Fin a) L) (W U : Submodule L (Fin a → L)) (hW : IsInv τ W) (hiso : IsoSub τ W U) (hE : EndSpanned τ U) : EndSpanned τ W := by sorry
