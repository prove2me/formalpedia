-- Prove2me | Theorems.hex_71.hex_38.Thm_GlobalTheory_HaarLeftInv_detNorm_mul
-- name    : GlobalTheory.HaarLeftInv.detNorm_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:20:22.318296+00:00
-- url     : https://prove2.me/theorems/7138f500-22a4-4547-86cc-1702db6bcfd7
-- title:
--   Haar Left Inv: det Norm mul
-- statement:
--   The Haar Left Inv construction uses the det Norm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulLeft.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulLeft.lean#L38-L43

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.HaarLeftInv
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.HaarLeftInv.detNorm_mul (x y : MatInf E j) : detNorm E j (x * y) = detNorm E j x * detNorm E j y := by sorry
