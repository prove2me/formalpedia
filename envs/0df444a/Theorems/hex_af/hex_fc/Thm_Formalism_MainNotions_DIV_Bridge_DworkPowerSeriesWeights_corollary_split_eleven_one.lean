-- Prove2me | Theorems.hex_af.hex_fc.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_corollary_split_eleven_one
-- name    : Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.corollary_split_eleven_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:18:20.362128+00:00
-- url     : https://prove2.me/theorems/affc0a78-28a8-55ab-b7e1-cb63a7d84e64
-- title:
--   Dwork Power Series Weights: corollary split eleven one
-- statement:
--   The Dwork Power Series Weights construction uses the corollary split eleven one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LocalBoundElevenComparison.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LocalBoundElevenComparison.lean#L56-L62

import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Definitions.hex_de.hex_b1.Def_Formalism_GaussJetBounds_OneLetterGaussJets_GainDominatesOddLevelSum
import Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel

theorem Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.corollary_split_eleven_one (hB : TieB) (hB0 : KernelFromExponentialTwist) (hF : TieFrame) (L : product_zeroth_first_parts.Loc) (hL : L.AdmB) : L.Cor2 11 1 := by sorry
