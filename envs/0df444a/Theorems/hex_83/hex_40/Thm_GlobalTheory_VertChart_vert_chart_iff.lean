-- Prove2me | Theorems.hex_83.hex_40.Thm_GlobalTheory_VertChart_vert_chart_iff
-- name    : GlobalTheory.VertChart.vert_chart_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:00:55.347559+00:00
-- url     : https://prove2.me/theorems/834065ff-6ee3-50f8-92cd-e8d98626b86a
-- title:
--   Vert Chart: vert chart iff
-- statement:
--   The Vert Chart construction uses the vert chart iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagChartWeightCurvature.lean#L123-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagChartWeightCurvature.lean#L123-L201

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.VertChart
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι]

theorem GlobalTheory.VertChart.vert_chart_iff : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ)
    (U : Set (ι → ℂ)) (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A e : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → IsUnitaryFlagFrame Y H π A e → ∀ y ∈ Y,
      ∀ lam : Fin n → ℝ, IsFlagChartAt π A y →
      ((∀ ξ, ξ ≠ 0 → fderiv ℂ π y ξ = 0 → 0 < diagVal (vertForm H π e lam y) ξ) ↔
        StrictAnti lam) := by sorry
