-- Prove2me | Theorems.hex_ab.hex_2d.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_letterLog_cc
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.letterLog_cc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:05:23.428265+00:00
-- url     : https://prove2.me/theorems/ab2d5e51-da7a-5d3b-a93a-7edc506be9b4
-- title:
--   Letter Log Integrality: letter Log cc
-- statement:
--   The Letter Log Integrality construction uses the letter Log cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L245-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L245-L251

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.letterLog_cc (l d : ℕ) [Fact l.Prime] [NeZero d] (x : V2 d) :
    MvPowerSeries.constantCoeff (letterLog (K := ℂ_[l]) l x) = 0 := by sorry
