-- Prove2me | Theorems.hex_75.hex_5a.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_constant_coeff_zero_of_vanishing
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.constant_coeff_zero_of_vanishing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:17:30.61098+00:00
-- url     : https://prove2.me/theorems/755aec55-7525-557e-87ad-ecf70fd2c69c
-- title:
--   Letter Log Integrality: constant coeff zero of vanishing
-- statement:
--   The Letter Log Integrality construction uses the constant coeff zero of vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L315-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L315-L320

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

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.constant_coeff_zero_of_vanishing (l d : ℕ) [Fact l.Prime] [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l]) (h : product_zeroth_first_parts.B3 l d be) :
    MvPowerSeries.constantCoeff be = 0 := by sorry
