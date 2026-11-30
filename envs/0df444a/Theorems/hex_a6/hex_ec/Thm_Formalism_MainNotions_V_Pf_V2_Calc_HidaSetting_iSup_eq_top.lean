-- Prove2me | Theorems.hex_a6.hex_ec.Thm_Formalism_MainNotions_V_Pf_V2_Calc_HidaSetting_iSup_eq_top
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.HidaSetting.iSup_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:30.497006+00:00
-- url     : https://prove2.me/theorems/a6ecfa8b-1ca9-5cd7-b856-a6923d04d0c1
-- title:
--   Hida Setting: i Sup eq top
-- statement:
--   The Hida Setting construction uses the i Sup eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L336-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L336-L337

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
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

theorem Formalism.MainNotions.V.Pf.V2.Calc.HidaSetting.iSup_eq_top {k : ℕ} (X : HidaSetting k) : ⨆ d, X.𝒜 d = ⊤ := by sorry
