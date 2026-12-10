-- Prove2me | Theorems.hex_db.hex_5d.Thm_GlobalTheory_T_exponential_chart_smooth_form
-- name    : GlobalTheory.T.exponential_chart_smooth_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T21:10:39.540778+00:00
-- url     : https://prove2.me/theorems/db5d65d4-c74a-5265-9a4b-bee19df957ba
-- title:
--   T: exponential chart smooth form
-- statement:
--   The T construction uses the exponential chart smooth form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialChartSmoothFormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialChartSmoothFormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_06.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialChartSmoothForm
import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_06.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialChartSmoothFormStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exponential_chart_smooth_form : ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (N : Set ((Fin d → ℂ) × (Fin d → ℂ))) (G : (Fin d → ℂ) × (Fin d → ℂ) → Fin d → ℂ) (q : (Fin d → ℂ) → (Fin d → ℂ) → ℝ) (z₀ : Fin d → ℂ), IsOpen U → z₀ ∈ U → IsOpen N → (z₀, 0) ∈ N → ContDiffOn ℝ ∞ G N → G (z₀, 0) = z₀ → HasFDerivAt (fun ξ => G (z₀, ξ)) (ContinuousLinearMap.id ℝ (Fin d → ℂ)) 0 → ContDiffOn ℝ ∞ (fun p : (Fin d → ℂ) × (Fin d → ℂ) => q p.1 p.2) (U ×ˢ Set.univ) → (∀ z ∈ U, ∀ (t : ℝ) ξ, q z (t • ξ) = t ^ 2 * q z ξ) → (∀ z ∈ U, ∀ ξ, ξ ≠ 0 → 0 < q z ξ) → ∃ δ : ℝ, 0 < δ ∧ ∃ U' : Set (Fin d → ℂ), IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧ (∀ z ∈ U', ∀ t : ℝ, 0 < t → t < δ → ∀ ξ, q z ξ < 1 → (z, t • ξ) ∈ N) ∧ ∀ ψ : (Fin d → ℂ) → ℝ, MeasureTheory.LocallyIntegrableOn ψ U MeasureTheory.volume → ∀ t : ℝ, 0 < t → t < δ → ContDiffOn ℝ ∞ (fun z => GlobalTheory.ChernReg.mean (q z) fun ξ => ψ (G (z, t • ξ))) U' := by sorry
