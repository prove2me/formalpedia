-- Prove2me | Theorems.hex_ae.hex_10.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_dev_reduce
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E4.dev_reduce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:05:35.605484+00:00
-- url     : https://prove2.me/theorems/ae108af6-9b76-5223-8253-5f2dc28f1fe5
-- title:
--   E4: dev reduce
-- statement:
--   The E4 construction uses the dev reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L260-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L260-L307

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

theorem Formalism.MainNotions.V.Pf.V2.Calc.E4.dev_reduce (hGr : RuleGr) (hIrr : RuleIrr) (hIso : RuleIso) (hShift : RuleShift)
    (hE1 : EulerAdditivityExactSequence) (hDev : RuleDev) {P : ℤ → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) {k : ℕ} (X : HidaSetting k) (ts : List (Deg k × X.R))
    (F : X.Mod) (hv : Valid X.𝒜 ts) (hF : F.IsGr X.𝒜) (hA : admitted X.𝒜 ts F.Ann)
    (H : ∀ 𝔮 : Ideal X.R, IsRel X.𝒜 𝔮 → F.Ann ≤ 𝔮 →
      ∀ᶠ m in atTop, P (chi ts ((GMod.self X.𝒜).quo 𝔮) m)) :
    ∀ᶠ m in atTop, P (chi ts F m) := by sorry
