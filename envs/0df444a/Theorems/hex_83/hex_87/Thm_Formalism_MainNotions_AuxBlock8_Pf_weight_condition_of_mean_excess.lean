-- Prove2me | Theorems.hex_83.hex_87.Thm_Formalism_MainNotions_AuxBlock8_Pf_weight_condition_of_mean_excess
-- name    : Formalism.MainNotions.AuxBlock8.Pf.weight_condition_of_mean_excess
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:54:00.320103+00:00
-- url     : https://prove2.me/theorems/83875ee4-c607-5ebc-a4ae-00bcafaefd6f
-- title:
--   Pf: weight condition of mean excess
-- statement:
--   The Pf construction uses the weight condition of mean excess property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L483-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L483-L501

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.weight_condition_of_mean_excess (X : Inst D L) (K : Consts) (h : MeanEx X K) : WeightVectorExists D L X K := by sorry
