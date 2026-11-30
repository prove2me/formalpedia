-- Prove2me | Theorems.hex_bf.hex_74.Thm_Formalism_MainNotions_V_Pf_V2_Calc_sub_isGr
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.sub_isGr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:33.76686+00:00
-- url     : https://prove2.me/theorems/bf745377-8124-5ba2-9f36-3a75780d2d3f
-- title:
--   Calc: sub is Gr
-- statement:
--   The Calc construction uses the sub is Gr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleGr.lean#L231-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleGr.lean#L231-L241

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
  (𝒜 : Deg k → Submodule B R) [GradedAlgebra 𝒜] {F : GMod B R k}

theorem Formalism.MainNotions.V.Pf.V2.Calc.sub_isGr [IsNoetherianRing R] (hF : F.IsGr 𝒜) {N : Submodule R F.M} (hN : F.IsHomSub N) :
    (F.sub N).IsGr 𝒜 := by sorry
