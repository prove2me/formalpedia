-- Prove2me | Theorems.hex_af.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_linear_separation
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.exists_linear_separation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:55:14.34354+00:00
-- url     : https://prove2.me/theorems/afc23f92-79f1-5e38-9f4a-ba1b9efc2e91
-- title:
--   Giv: exists linear separation
-- statement:
--   The Giv construction uses the exists linear separation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalOrbitChart.lean#L49-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalOrbitChart.lean#L49-L111

import Mathlib
import Definitions.hex_81.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLocalOrbitChart
import Definitions.hex_ec.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PLevelSetLocalInj
import Definitions.hex_91.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolution
import Definitions.hex_02.hex_30.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree

theorem GlobalTheory.CompanionTheory.Ar.Giv.exists_linear_separation {σ : Type} [Fintype σ] (I : Ideal (MvPolynomial σ ℂ)) (w : σ → ℂ) (n : ℕ)
    (hcard : Fintype.card σ ≤ Module.finrank ℂ (ReciprocityTheory.AnForm.R.jacSpanAt I w) + n) :
    ∃ (π : (σ → ℂ) →L[ℂ] (Fin n → ℂ)) (B : Set (σ → ℂ)), IsOpen B ∧ w ∈ B ∧
      ∀ u ∈ B, ∀ v ∈ B, (∀ h ∈ I, eval u h = 0) → (∀ h ∈ I, eval v h = 0) → π u = π v → u = v := by sorry
