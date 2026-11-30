-- Prove2me | Theorems.hex_8a.hex_67.Thm_GlobalTheory_T_interpolated_metric_positive
-- name    : GlobalTheory.T.interpolated_metric_positive
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:30.021169+00:00
-- url     : https://prove2.me/theorems/8a673b1a-f9a4-5ab6-8ead-7a993d2a7276
-- title:
--   T: interpolated metric positive
-- statement:
--   The T construction uses the interpolated metric positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedMetricPositiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedMetricPositiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricPositive
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricPositiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.interpolated_metric_positive : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {Cμ : ℝ} {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r s : (ι → ℂ) → ℝ}, IsPosFrame U H₀ → IsPosFrame U H → (∀ z ∈ U, Real.exp 1 ≤ r z) → ContDiffOn ℝ ∞ s U → (∀ z ∈ U, s z ∈ Icc (0 : ℝ) 1) → PowComparable U r Cμ H₀ H → IsPosFrame U (interp H₀ H s) ∧ PowComparable U r Cμ H₀ (interp H₀ H s) ∧ ∀ (σ : Type) (blk : n → σ), IsBlockDiag blk U H₀ → IsBlockDiag blk U H → IsBlockDiag blk U (interp H₀ H s) := by sorry
