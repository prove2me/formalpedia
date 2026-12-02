-- Prove2me | Theorems.hex_94.hex_b6.Thm_Formalism_MainNotions_V_Pf_V2_Calc_euler_rule_two_of_graded_finite_iso
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.euler_rule_two_of_graded_finite_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:57.103618+00:00
-- url     : https://prove2.me/theorems/94b66bb6-098e-565b-8eab-c368f92b8c65
-- title:
--   Calc: euler rule two of graded finite iso
-- statement:
--   The Calc construction uses the euler rule two of graded finite iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerIndependenceOfOrder.lean#L586-L616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerIndependenceOfOrder.lean#L586-L616

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open E2

theorem Formalism.MainNotions.V.Pf.V2.Calc.euler_rule_two_of_graded_finite_iso : RuleGr → RuleFin → RuleIso → EulerAdditivityExactSequence → EulerIndependenceOfOrder := by sorry
