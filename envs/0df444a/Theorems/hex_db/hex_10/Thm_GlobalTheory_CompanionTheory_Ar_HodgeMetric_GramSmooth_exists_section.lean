-- Prove2me | Theorems.hex_db.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_exists_section
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.exists_section
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:59:29.583131+00:00
-- url     : https://prove2.me/theorems/db10cacc-c08c-595b-b0d5-23ddad24012a
-- title:
--   Gram Smooth: exists section
-- statement:
--   The Gram Smooth construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L132-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L132-L178

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.exists_section {n a : ℕ} (h : a ≤ n) {u₀ : Fin n → ℂ} (hu : u₀ ∈ Flat.punct n a 1) :
    ∃ σ : (Fin n → ℂ) → Fin n → ℂ, ContDiffAt ℝ ∞ σ u₀ ∧
      ∀ᶠ u in 𝓝 u₀, σ u ∈ logCover h ∧ expCover a (σ u) = u := by sorry
