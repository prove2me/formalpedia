-- Prove2me | Theorems.hex_92.hex_63.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isInternal_map
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.isInternal_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:55.116362+00:00
-- url     : https://prove2.me/theorems/9263aa4c-2f40-5fde-b502-32a54b6932d5
-- title:
--   Calc: is Internal map
-- statement:
--   The Calc construction uses the is Internal map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleGr.lean#L49-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleGr.lean#L49-L84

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
variable {ι : Type} [DecidableEq ι] {B M P : Type} [CommRing B] [AddCommGroup M] [Module B M]
  [AddCommGroup P] [Module B P] (ℳ : ι → Submodule B M) [Decomposition ℳ]

theorem Formalism.MainNotions.V.Pf.V2.Calc.isInternal_map (g : M →ₗ[B] P) (hg : Function.Surjective g)
    (hN : ∀ x : M, g x = 0 → ∀ m : ι, g (decompose ℳ x m : M) = 0) :
    IsInternal (fun m => (ℳ m).map g) := by sorry
