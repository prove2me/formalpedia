-- Prove2me | Theorems.hex_ce.hex_39.Thm_Formalism_MainNotions_V_Pf_V2_Calc_exists_prime_ker
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.exists_prime_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:48.482355+00:00
-- url     : https://prove2.me/theorems/ce39fcbe-ce26-53aa-aeaf-0fc1cfa088e8
-- title:
--   Calc: exists prime ker
-- statement:
--   The Calc construction uses the exists prime ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L149-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L149-L190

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

theorem Formalism.MainNotions.V.Pf.V2.Calc.exists_prime_ker [IsNoetherianRing R] {G : GMod B R k} (hG : G.IsGr 𝒜)
    [Nontrivial G.M] :
    ∃ (d : Deg k) (x : G.M), x ∈ G.gr d ∧
      Ideal.IsPrime (LinearMap.ker (LinearMap.toSpanSingleton R G.M x)) := by sorry
