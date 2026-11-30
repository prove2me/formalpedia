-- Prove2me | Theorems.hex_81.hex_b3.Thm_P2M_GlobalTheory_UnitaryCoords_uMat_mul_inv__a6434ecefd71
-- name    : P2M_GlobalTheory_UnitaryCoords_uMat_mul_inv__a6434ecefd71
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:22.585364+00:00
-- url     : https://prove2.me/theorems/81b3c6bf-dac0-5252-9e90-0709c9e6e526
-- title:
--   P2 M Global Theory Unitary Coords u Mat mul inv  a6434ecefd71: P2 M Global Theory Unitary Coords u Mat mul inv  a6434ecefd71
-- statement:
--   The P2 M Global Theory Unitary Coords u Mat mul inv  a6434ecefd71 construction uses the P2 M Global Theory Unitary Coords u Mat mul inv  a6434ecefd71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJLieCoordsConjLinear.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJLieCoordsConjLinear.lean#L36-L37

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

theorem P2M_GlobalTheory_UnitaryCoords_uMat_mul_inv__a6434ecefd71 {n : ℕ} {ε : Fin n → Bool} (a : UJ ε) : uMat a * uMat a⁻¹ = 1 := by sorry

alias «GlobalTheory».«UnitaryCoords».«uMat_mul_inv'» := P2M_GlobalTheory_UnitaryCoords_uMat_mul_inv__a6434ecefd71
