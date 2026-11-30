-- Prove2me | Theorems.hex_d6.hex_e6.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isHomSub_of_comp_mem
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.isHomSub_of_comp_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:46.872229+00:00
-- url     : https://prove2.me/theorems/d6e6c62a-bf86-45be-a005-d81dc8ce178b
-- title:
--   Calc: is Hom Sub of comp mem
-- statement:
--   The Calc construction uses the is Hom Sub of comp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleGr.lean#L216-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleGr.lean#L216-L222

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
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
  (𝒜 : Deg k → Submodule B R) (F : GMod B R k) [Decomposition F.gr]
variable [GradedAlgebra 𝒜]
omit [GradedAlgebra 𝒜]

theorem Formalism.MainNotions.V.Pf.V2.Calc.isHomSub_of_comp_mem {N : Submodule R F.M}
    (hN : ∀ x ∈ N, ∀ m, (decompose F.gr x m : F.M) ∈ N) : F.IsHomSub N := by sorry
