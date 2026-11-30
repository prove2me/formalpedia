-- Prove2me | Theorems.hex_aa.hex_71.Thm_P2M_GlobalTheory_UnitaryCoords_uMat_mul__85a23a60ddc3
-- name    : P2M_GlobalTheory_UnitaryCoords_uMat_mul__85a23a60ddc3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:49.227071+00:00
-- url     : https://prove2.me/theorems/aa71671c-d698-5abb-a244-22b2bcf95ac5
-- title:
--   P2 M Global Theory Unitary Coords u Mat mul  85a23a60ddc3: P2 M Global Theory Unitary Coords u Mat mul  85a23a60ddc3
-- statement:
--   The P2 M Global Theory Unitary Coords u Mat mul  85a23a60ddc3 construction uses the P2 M Global Theory Unitary Coords u Mat mul  85a23a60ddc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJLieCoordsConjLinear.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJLieCoordsConjLinear.lean#L34-L34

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

theorem P2M_GlobalTheory_UnitaryCoords_uMat_mul__85a23a60ddc3 {n : ℕ} {ε : Fin n → Bool} (a b : UJ ε) : uMat (a * b) = uMat a * uMat b := by sorry

alias «GlobalTheory».«UnitaryCoords».«uMat_mul'» := P2M_GlobalTheory_UnitaryCoords_uMat_mul__85a23a60ddc3
