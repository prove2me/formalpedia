-- Prove2me | Theorems.hex_78.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Num_exists_monomial_mixExpansion
-- name    : GlobalTheory.CompanionTheory.Ar.Num.exists_monomial_mixExpansion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:51:35.107803+00:00
-- url     : https://prove2.me/theorems/78303491-eb8c-511c-bf5b-ddab7b6c8271
-- title:
--   Num: exists monomial mix Expansion
-- statement:
--   The Num construction uses the exists monomial mix Expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsMixedDifferenceExpansion.lean#L11-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsMixedDifferenceExpansion.lean#L11-L65

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f3.hex_62.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsMixedDifferenceExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Num.exists_monomial_mixExpansion {σ : Type} [Fintype σ] (d : ℕ) :
    ∀ s : σ →₀ ℕ, s.degree = d → ∃ Gs : σ → MvPolynomial (σ ⊕ σ) ℝ,
      mixDiff (monomial s (1 : ℝ)) = ∑ i, (X (Sum.inl i) - X (Sum.inr i)) * Gs i ∧
      ∀ i, (Gs i).IsHomogeneous (d - 1) ∧ (d = 0 → Gs i = 0) := by sorry
