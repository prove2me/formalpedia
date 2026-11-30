-- Prove2me | Theorems.hex_c3.hex_6a.Thm_GlobalTheory_InterpConvex_interp_isPosFrame_comparable_blockDiag
-- name    : GlobalTheory.InterpConvex.interp_isPosFrame_comparable_blockDiag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:51:32.597803+00:00
-- url     : https://prove2.me/theorems/c36a0f0c-d200-4a75-a697-7082fd490692
-- title:
--   Interp Convex: interp is Pos Frame comparable block Diag
-- statement:
--   The Interp Convex construction uses the interp is Pos Frame comparable block Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedMetricPositive.lean#L7-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedMetricPositive.lean#L7-L67

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_bd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricPositive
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
open GlobalTheory GlobalTheory.InterpConvex

theorem GlobalTheory.InterpConvex.interp_isPosFrame_comparable_blockDiag : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {Cμ : ℝ} {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r s : (ι → ℂ) → ℝ}, IsPosFrame U H₀ → IsPosFrame U H → (∀ z ∈ U, Real.exp 1 ≤ r z) → ContDiffOn ℝ ∞ s U → (∀ z ∈ U, s z ∈ Icc (0 : ℝ) 1) → PowComparable U r Cμ H₀ H → IsPosFrame U (interp H₀ H s) ∧ PowComparable U r Cμ H₀ (interp H₀ H s) ∧ ∀ (σ : Type) (blk : n → σ), IsBlockDiag blk U H₀ → IsBlockDiag blk U H → IsBlockDiag blk U (interp H₀ H s) := by sorry
