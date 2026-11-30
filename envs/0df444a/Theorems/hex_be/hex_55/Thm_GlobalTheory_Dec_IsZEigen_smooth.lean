-- Prove2me | Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
-- name    : GlobalTheory.Dec.IsZEigen.smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:31:38.689766+00:00
-- url     : https://prove2.me/theorems/be551081-8956-5466-9e88-6372305402a4
-- title:
--   Is ZEigen: smooth
-- statement:
--   The Is ZEigen construction uses the smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PosPartUnitaryMul.lean#L183-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PosPartUnitaryMul.lean#L183-L184

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec
variable {n : ℕ}

theorem GlobalTheory.Dec.IsZEigen.smooth {ε : Fin n → Bool} {χ : Fin n → ℂ} {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (h : IsZEigen ε χ f) : Formalism.REAL.SmoothOnG ε f := by sorry
