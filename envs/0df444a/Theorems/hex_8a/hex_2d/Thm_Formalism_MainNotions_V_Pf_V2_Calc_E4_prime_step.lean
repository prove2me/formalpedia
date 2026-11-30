-- Prove2me | Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_prime_step
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E4.prime_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:05:51.804951+00:00
-- url     : https://prove2.me/theorems/8a2d235e-2654-4407-b820-74c99edd1b86
-- title:
--   E4: prime step
-- statement:
--   The E4 construction uses the prime step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L309-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L309-L336

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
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
open Formalism.MainNotions.V.Pf.V2.Calc.E4

theorem Formalism.MainNotions.V.Pf.V2.Calc.E4.prime_step (hGr : RuleGr) (hIso : RuleIso) (hNzd : RuleNzd) (hE1 : EulerAdditivityExactSequence) {k : ℕ}
    (X : HidaSetting k) (𝔮 : Ideal X.R) (hq : IsRel X.𝒜 𝔮) (d : Deg k) (s : X.R)
    (ts : List (Deg k × X.R)) (hv : Valid X.𝒜 ((d, s) :: ts)) (hA : admitted X.𝒜 ((d, s) :: ts) 𝔮) :
    ∃ σ ∈ X.𝒜 d, σ ∉ 𝔮 ∧ admitted X.𝒜 ts (𝔮 ⊔ Ideal.span {σ}) ∧
      ∀ᶠ m in atTop, chi ((d, s) :: ts) ((GMod.self X.𝒜).quo 𝔮) m
        = chi ts (((GMod.self X.𝒜).quo 𝔮).quot σ) m := by sorry
