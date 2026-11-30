-- Prove2me | Theorems.hex_8d.hex_49.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isPrime_of_dec
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.isPrime_of_dec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:56.033301+00:00
-- url     : https://prove2.me/theorems/8d497d43-ebe9-5e1c-b891-0976d5098db9
-- title:
--   Calc: is Prime of dec
-- statement:
--   The Calc construction uses the is Prime of dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L11-L18

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev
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
open DirectSum

theorem Formalism.MainNotions.V.Pf.V2.Calc.isPrime_of_dec {ι B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι] [dec : DecidableEq ι]
    (𝒜 : ι → Submodule B R) [GradedRing 𝒜] {I : Ideal R} (hI : I.IsHomogeneous 𝒜)
    (hne : I ≠ ⊤)
    (h : ∀ {x y : R}, SetLike.IsHomogeneousElem 𝒜 x → SetLike.IsHomogeneousElem 𝒜 y →
      x * y ∈ I → x ∈ I ∨ y ∈ I) : I.IsPrime := by sorry
