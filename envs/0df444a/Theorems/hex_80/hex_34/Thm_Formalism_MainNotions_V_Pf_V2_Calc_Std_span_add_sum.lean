-- Prove2me | Theorems.hex_80.hex_34.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Std_span_add_sum
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.Std.span_add_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:07:41.433749+00:00
-- url     : https://prove2.me/theorems/80346d7e-9803-5386-b5d5-cd3b37eda0b1
-- title:
--   Std: span add sum
-- statement:
--   The Std construction uses the span add sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L149-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L149-L166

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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}

theorem Formalism.MainNotions.V.Pf.V2.Calc.Std.span_add_sum [IsLocalRing B] (h : Std 𝒜) (S : Finset (Fin k)) :
    ∀ m, 0 ≤ m → Ideal.span (𝒜 (m + ∑ i ∈ S, e i) : Set R) ≤
      Ideal.span (𝒜 m : Set R) * ∏ i ∈ S, Ideal.span (𝒜 (e i) : Set R) := by sorry
