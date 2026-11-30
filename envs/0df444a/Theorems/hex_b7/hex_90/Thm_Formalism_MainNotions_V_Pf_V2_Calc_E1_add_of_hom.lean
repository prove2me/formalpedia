-- Prove2me | Theorems.hex_b7.hex_90.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_add_of_hom
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E1.add_of_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:06:51.067495+00:00
-- url     : https://prove2.me/theorems/b790066e-9314-5082-a4b2-2514fdaa3981
-- title:
--   E1: add of hom
-- statement:
--   The E1 construction uses the add of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityExactSequence.lean#L371-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityExactSequence.lean#L371-L380

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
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
open Formalism.MainNotions.V.Pf.V2.Calc.E1

theorem Formalism.MainNotions.V.Pf.V2.Calc.E1.add_of_hom {k : ℕ} (X : HidaSetting k) (hGr : RuleGr) (ts : List (Deg k × X.R))
    (ih : ∀ F' F F'' : X.Mod, F'.IsGr X.𝒜 → F.IsGr X.𝒜 → F''.IsGr X.𝒜 → SES F' F F'' →
      admitted X.𝒜 ts F.Ann → ∀ᶠ m in atTop, chi ts F m = chi ts F' m + chi ts F'' m)
    {G H : X.Mod} (hG : G.IsGr X.𝒜) (hH : H.IsGr X.𝒜) (φ : G.M →ₗ[X.R] H.M)
    (hφ : ∀ m, ∀ x ∈ G.gr m, φ x ∈ H.gr m) (hA : admitted X.𝒜 ts G.Ann) :
    ∀ᶠ m in atTop, chi ts G m =
      chi ts (G.sub (LinearMap.ker φ)) m + chi ts (H.sub (LinearMap.range φ)) m := by sorry
