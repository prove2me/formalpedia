-- Prove2me | Theorems.hex_7f.hex_c3.Thm_Formalism_MainNotions_V_Pf_V2_Calc_length_ne_top_of_max
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.length_ne_top_of_max
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:08:47.773618+00:00
-- url     : https://prove2.me/theorems/7fc34d9f-6db2-4a65-8f5b-0718b6fcea72
-- title:
--   Calc: length ne top of max
-- statement:
--   The Calc construction uses the length ne top of max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L13-L23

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
variable {B : Type} [CommRing B] [IsLocalRing B]

theorem Formalism.MainNotions.V.Pf.V2.Calc.length_ne_top_of_max {M : Type} [AddCommGroup M] [Module B M] [Module.Finite B M]
    (h : ∀ b ∈ maximalIdeal B, ∀ y : M, b • y = 0) : Module.length B M ≠ ⊤ := by sorry
