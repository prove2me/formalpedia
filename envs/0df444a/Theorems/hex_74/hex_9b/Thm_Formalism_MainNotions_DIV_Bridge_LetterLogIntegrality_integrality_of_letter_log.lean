-- Prove2me | Theorems.hex_74.hex_9b.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_integrality_of_letter_log
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.integrality_of_letter_log
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:17:29.178356+00:00
-- url     : https://prove2.me/theorems/749b49a9-2de1-5dae-adf1-68ddd2c19f74
-- title:
--   Letter Log Integrality: integrality of letter log
-- statement:
--   The Letter Log Integrality construction uses the integrality of letter log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L322-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L322-L328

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

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.integrality_of_letter_log (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l]) (h3 : product_zeroth_first_parts.B3 l d be)
    (h4 : product_zeroth_first_parts.B4 l d be) :
    (Integral (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de1 be))) ∧
      MvPowerSeries.constantCoeff (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de1 be))) = 1) ∧
    (Integral (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de2 be))) ∧
      MvPowerSeries.constantCoeff (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de2 be))) = 1) := by sorry
