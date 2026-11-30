-- Prove2me | Theorems.hex_b8.hex_6c.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_lint_affine
-- name    : PositivityTheory.KB.LocalOverlapAverage.SimpM.lint_affine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:27:51.172938+00:00
-- url     : https://prove2.me/theorems/b86caf13-3da4-5d9a-b46d-2fc3d75d6108
-- title:
--   Simp M: lint affine
-- statement:
--   The Simp M construction uses the lint affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L86-L93

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem PositivityTheory.KB.LocalOverlapAverage.SimpM.lint_affine (μ : Measure V) [μ.IsAddHaarMeasure] (T : V →ₗ[ℝ] V) (hT : LinearMap.det T ≠ 0) (c : V)
    {G : V → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (T x + c) ∂μ = ENNReal.ofReal |(LinearMap.det T)⁻¹| * ∫⁻ x, G x ∂μ := by sorry
