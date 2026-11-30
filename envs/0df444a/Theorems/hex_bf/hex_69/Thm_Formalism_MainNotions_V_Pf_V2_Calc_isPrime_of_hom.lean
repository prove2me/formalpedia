-- Prove2me | Theorems.hex_bf.hex_69.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isPrime_of_hom
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.isPrime_of_hom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:07:32.490272+00:00
-- url     : https://prove2.me/theorems/bf69017c-ac2b-5c48-b31a-16125f99ed53
-- title:
--   Calc: is Prime of hom
-- statement:
--   The Calc construction uses the is Prime of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L22-L27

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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]

theorem Formalism.MainNotions.V.Pf.V2.Calc.isPrime_of_hom (𝒜 : Deg k → Submodule B R) [inst : GradedAlgebra 𝒜] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (hne : I ≠ ⊤)
    (h : ∀ {x y : R}, SetLike.IsHomogeneousElem 𝒜 x → SetLike.IsHomogeneousElem 𝒜 y →
      x * y ∈ I → x ∈ I ∨ y ∈ I) : I.IsPrime := by sorry
