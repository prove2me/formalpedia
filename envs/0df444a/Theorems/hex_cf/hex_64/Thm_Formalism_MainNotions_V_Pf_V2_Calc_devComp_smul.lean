-- Prove2me | Theorems.hex_cf.hex_64.Thm_Formalism_MainNotions_V_Pf_V2_Calc_devComp_smul
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.devComp_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:07:10.87786+00:00
-- url     : https://prove2.me/theorems/cf6475cd-616a-55a9-8d20-1ba500a3ac30
-- title:
--   Calc: dev Comp smul
-- statement:
--   The Calc construction uses the dev Comp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L110-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L110-L132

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
variable (𝒜 : Deg k → Submodule B R) [GradedAlgebra 𝒜]

theorem Formalism.MainNotions.V.Pf.V2.Calc.devComp_smul {F : GMod B R k} (hF : F.IsGr 𝒜) [Decomposition F.gr] {d : Deg k} {x : F.M}
    (hx : x ∈ F.gr d) (a : R) (m : Deg k) :
    ((decompose F.gr (a • x) m : F.gr m) : F.M) = ((decompose 𝒜 a (m - d) : 𝒜 (m - d)) : R) • x := by sorry
