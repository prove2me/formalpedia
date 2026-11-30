-- Prove2me | Theorems.hex_57.hex_75.Thm_GlobalTheory_TypeValNN_typePrime_valuationSum_eq_logGap_all
-- name    : GlobalTheory.TypeValNN.typePrime_valuationSum_eq_logGap_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:11:36.88029+00:00
-- url     : https://prove2.me/theorems/57754ed8-c4ee-5e8d-8da7-e3476ba00749
-- title:
--   Type Val NN: type Prime valuation Sum eq log Gap all
-- statement:
--   The Type Val NN construction uses the type Prime valuation Sum eq log Gap all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypePrimeValuationSumEqLogGapFamily.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypePrimeValuationSumEqLogGapFamily.lean#L13-L24

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeValuationSumEqLogGapFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeValNN

theorem GlobalTheory.TypeValNN.typePrime_valuationSum_eq_logGap_all (D : D7) (X : ErrX D) : Formalism.MainNotions.WeightDegreeSizes.NormDecompositionCond D X := by sorry
