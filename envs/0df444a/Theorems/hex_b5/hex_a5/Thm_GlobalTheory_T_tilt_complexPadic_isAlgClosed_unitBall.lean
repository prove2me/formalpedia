-- Prove2me | Theorems.hex_b5.hex_a5.Thm_GlobalTheory_T_tilt_complexPadic_isAlgClosed_unitBall
-- name    : GlobalTheory.T.tilt_complexPadic_isAlgClosed_unitBall
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:48.421585+00:00
-- url     : https://prove2.me/theorems/b5a59459-5b46-5591-96f6-53bfc45a8982
-- title:
--   T: tilt complex Padic is Alg Closed unit Ball
-- statement:
--   The T construction uses the tilt complex Padic is Alg Closed unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltComplexPadicIsAlgClosedUnitBallStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltComplexPadicIsAlgClosedUnitBallStatement.lean#L8-L9

import Mathlib
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltComplexPadicIsAlgClosedUnitBall
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_57.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltComplexPadicIsAlgClosedUnitBallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tilt_complexPadic_isAlgClosed_unitBall : ∀ (l : ℕ) [Fact l.Prime], IsAlgClosed (Tilt ℂ_[l] NormedField.valuation (GroundTheory.PAdicHodge.normInteger ℂ_[l]) GroundTheory.PAdicHodge.normInteger_integers l) ∧ ∃ ι : Fl l →+* (Tilt ℂ_[l] NormedField.valuation (GroundTheory.PAdicHodge.normInteger ℂ_[l]) GroundTheory.PAdicHodge.normInteger_integers l), (∀ x, GroundTheory.PAdicHodge.tiltSharp ℂ_[l] l (ι x) = sh x) ∧ (∀ z : (Tilt ℂ_[l] NormedField.valuation (GroundTheory.PAdicHodge.normInteger ℂ_[l]) GroundTheory.PAdicHodge.normInteger_integers l), ‖z‖ ≤ 1 → ∃ x, ι x = z) := by sorry
