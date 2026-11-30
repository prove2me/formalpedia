-- Prove2me | Theorems.hex_84.hex_09.Thm_Formalism_InvariantFactorPaths_G7_gauss_b
-- name    : Formalism.InvariantFactorPaths.G7.gauss_b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:43:46.0726+00:00
-- url     : https://prove2.me/theorems/84097ce0-ec6e-5ea1-a59f-d791572e0c9d
-- title:
--   G7: gauss b
-- statement:
--   The G7 construction uses the gauss b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGauss.lean#L361-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EGauss.lean#L361-L361

import Mathlib
import Definitions.hex_19.hex_99.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementG
import Definitions.hex_80.hex_12.Def_Formalism_GaussJetBounds_GaussJetProofs_GField
import Definitions.hex_7d.hex_f4.Def_Formalism_GaussJetBounds_GaussJetProofs_FJEval
import Definitions.hex_19.hex_b5.Def_Formalism_GaussJetBounds_GaussJetProofs_Labels
import Definitions.hex_ef.hex_73.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KOneConsequence
import Definitions.hex_24.hex_f9.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGauss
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
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral frameJet jetPair minorProd)
open Formalism.GrowthSums (gamP rhoP gainG excessGain)
open EGauss

theorem Formalism.InvariantFactorPaths.G7.gauss_b : GaussB := by sorry
