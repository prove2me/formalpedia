-- Prove2me | Theorems.hex_ae.hex_7a.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_exact_coefficient_difference
-- name    : Formalism.LFunctionChainParameters.SectionsFourToSixTransfer.exact_coefficient_difference
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:08:04.75639+00:00
-- url     : https://prove2.me/theorems/ae7adf11-e265-4f23-99e6-be25e09a8b2e
-- title:
--   Sections Four To Six Transfer: exact coefficient difference
-- statement:
--   The Sections Four To Six Transfer construction uses the exact coefficient difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/SecondPriceSumWeightsUncovered.lean#L525-L549
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/SecondPriceSumWeightsUncovered.lean#L525-L549

import Definitions.hex_57.hex_f5.Def_Formalism_SizeWindowBrackets_TranslateWordBoundHypotheses
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.SectionsFourToSixTransfer
open Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LatticeToWeightTransfer

theorem Formalism.LFunctionChainParameters.SectionsFourToSixTransfer.exact_coefficient_difference : ExactCoeffDiff := by sorry
