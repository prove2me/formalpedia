-- Prove2me | Theorems.hex_ba.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Num_exists_mixExpansion_mixDiff
-- name    : GlobalTheory.CompanionTheory.Ar.Num.exists_mixExpansion_mixDiff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:51:26.406219+00:00
-- url     : https://prove2.me/theorems/bad5e92b-2859-5653-87d7-312c04ddda41
-- title:
--   Num: exists mix Expansion mix Diff
-- statement:
--   The Num construction uses the exists mix Expansion mix Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsMixedDifferenceExpansion.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsMixedDifferenceExpansion.lean#L67-L93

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

theorem GlobalTheory.CompanionTheory.Ar.Num.exists_mixExpansion_mixDiff (σ : Type) [Fintype σ] (n : ℕ) (F : MvPolynomial σ ℝ)
    (hF : F.IsHomogeneous n) : ∃ Gs, IsMixExpansion (n - 1) (mixDiff F) Gs := by sorry
