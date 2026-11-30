-- Prove2me | Theorems.hex_93.hex_2a.Thm_GlobalTheory_UnitaryCoords_conjTranspose_mul_J
-- name    : GlobalTheory.UnitaryCoords.conjTranspose_mul_J
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:19:45.180628+00:00
-- url     : https://prove2.me/theorems/932aee4b-c3e4-48fc-a898-2d27813389fa
-- title:
--   Unitary Coords: conj Transpose mul J
-- statement:
--   The Unitary Coords construction uses the conj Transpose mul J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJLieCoordsConjLinear.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJLieCoordsConjLinear.lean#L39-L44

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_97.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJLieCoordsConjLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCoords
open Formalism.REAL

theorem GlobalTheory.UnitaryCoords.conjTranspose_mul_J {n : ℕ} {ε : Fin n → Bool} (a : UJ ε) :
    (uMat a)ᴴ * Jm ε = Jm ε * uMat a⁻¹ := by sorry
