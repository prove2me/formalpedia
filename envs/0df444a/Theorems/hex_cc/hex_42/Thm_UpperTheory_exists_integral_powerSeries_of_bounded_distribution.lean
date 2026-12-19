-- Prove2me | Theorems.hex_cc.hex_42.Thm_UpperTheory_exists_integral_powerSeries_of_bounded_distribution
-- name    : UpperTheory.exists_integral_powerSeries_of_bounded_distribution
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:50:43.513489+00:00
-- url     : https://prove2.me/theorems/cc42ff45-e0ab-54f2-8ab7-cc62b3327f8f
-- title:
--   Upper Theory: exists integral power Series of bounded distribution
-- statement:
--   The Upper Theory construction uses the exists integral power Series of bounded distribution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralPowerSeriesBounds/ExistsIntegralPowerSeriesOfBoundedDistribution.lean#L6-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralPowerSeriesBounds/ExistsIntegralPowerSeriesOfBoundedDistribution.lean#L6-L58

import Definitions.hex_ef.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_RhoFrob
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_c3.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IntegralPowerSeriesBounds_ExistsIntegralPowerSeriesOfBoundedDistribution
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_ChooseForms_single
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_NewPrime_IsChar_single
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ

theorem UpperTheory.exists_integral_powerSeries_of_bounded_distribution :
    ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (ν : ∀ M : ℕ, (ZMod (l ^ M) → Qbar l) →ₗ[Qbar l] Qbar l),
      (∀ M, 1 ≤ M → ∀ (g : ZMod (l ^ M) → Qbar l) (g' : ZMod (l ^ (M + 1)) → Qbar l), (∀ y : ℕ, g' y = g y) → ν (M + 1) g' = ν M g) →
      (∀ M, 1 ≤ M → ∀ x : ZMod (l ^ M), ν M (Pi.single x 1) ∈ c.O) →
      ∃ L : PowerSeries (Qbar l), (∀ n, L.coeff n ∈ c.O) ∧ ∀ r, 1 ≤ r → ∀ z : Qbar l, z ^ (l ^ r) = 1 →
        Cg (2 * r) (tval L (l ^ (3 * r)) z) (ν r (fun x => z ^ x.val)) := by sorry
