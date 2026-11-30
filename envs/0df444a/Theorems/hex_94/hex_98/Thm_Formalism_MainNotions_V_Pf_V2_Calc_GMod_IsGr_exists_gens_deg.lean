-- Prove2me | Theorems.hex_94.hex_98.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_exists_gens_deg
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.exists_gens_deg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:58.817363+00:00
-- url     : https://prove2.me/theorems/94987327-cc53-42c1-82b7-a4dcd029f769
-- title:
--   Is Gr: exists gens deg
-- statement:
--   The Is Gr construction uses the exists gens deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L298-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L298-L306

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}

theorem Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.exists_gens_deg {F : GMod B R k} (hF : F.IsGr 𝒜) :
    ∃ (T : Finset F.M) (dg : F.M → Deg k), (∀ x ∈ T, x ∈ F.gr (dg x)) ∧
      Submodule.span R (T : Set F.M) = ⊤ := by sorry
