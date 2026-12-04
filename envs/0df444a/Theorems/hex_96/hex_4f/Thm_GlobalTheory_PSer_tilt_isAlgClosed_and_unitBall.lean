-- Prove2me | Theorems.hex_96.hex_4f.Thm_GlobalTheory_PSer_tilt_isAlgClosed_and_unitBall
-- name    : GlobalTheory.PSer.tilt_isAlgClosed_and_unitBall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:48:26.839512+00:00
-- url     : https://prove2.me/theorems/964f2dec-696f-54b6-a81d-cd17562c5762
-- title:
--   PSer: tilt is Alg Closed and unit Ball
-- statement:
--   The PSer construction uses the tilt is Alg Closed and unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltComplexPadicIsAlgClosedUnitBall.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltComplexPadicIsAlgClosedUnitBall.lean#L13-L26

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_a5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltIntegersCpEquivCompatibleUntilt
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltComplexPadicIsAlgClosedUnitBall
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
open GlobalTheory GlobalTheory.PSer
open GroundTheory.PAdicHodge

theorem GlobalTheory.PSer.tilt_isAlgClosed_and_unitBall : ∀ (l : ℕ) [Fact l.Prime], IsAlgClosed (Tilt ℂ_[l] NormedField.valuation (GroundTheory.PAdicHodge.normInteger ℂ_[l]) GroundTheory.PAdicHodge.normInteger_integers l) ∧ ∃ ι : Fl l →+* (Tilt ℂ_[l] NormedField.valuation (GroundTheory.PAdicHodge.normInteger ℂ_[l]) GroundTheory.PAdicHodge.normInteger_integers l), (∀ x, GroundTheory.PAdicHodge.tiltSharp ℂ_[l] l (ι x) = sh x) ∧ (∀ z : (Tilt ℂ_[l] NormedField.valuation (GroundTheory.PAdicHodge.normInteger ℂ_[l]) GroundTheory.PAdicHodge.normInteger_integers l), ‖z‖ ≤ 1 → ∃ x, ι x = z) := by sorry
