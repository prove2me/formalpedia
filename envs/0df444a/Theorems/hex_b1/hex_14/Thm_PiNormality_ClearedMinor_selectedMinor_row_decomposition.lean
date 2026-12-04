-- Prove2me | Theorems.hex_b1.hex_14.Thm_PiNormality_ClearedMinor_selectedMinor_row_decomposition
-- name    : PiNormality.ClearedMinor.selectedMinor_row_decomposition
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:23.243319+00:00
-- url     : https://prove2.me/theorems/b1142244-09cb-546d-bfbb-8465fd01f488
-- title:
--   Integral row decomposition of the cleared minor
-- statement:
--   When every denominator is a power of the same base $b$, the cleared minor has a finite row expansion indexed by a common label set. Each coefficient factors into the power of $b$ given by label cost minus row offset and an integer row scalar. The vector associated with a label has Gaussian integer coordinates.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedMinor.lean#L60-L89

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows
open PiNormality.ClearedMinor

theorem PiNormality.ClearedMinor.selectedMinor_row_decomposition {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    (∀ (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H),
      labelScalar (F := F) q ρ t ∈ (Int.castRingHom ℂ).range) ∧
    (∀ t σ, labelVector p selection t σ ∈ GaussianInt.toComplex.range) ∧
    (∀ ρ σ, clearedMatrix (F := F) p q selection ρ σ =
      ∑ t, ((b : ℂ) ^ (labelCost n t - rowOffset n ρ) * labelScalar (F := F) q ρ t) *
        labelVector p selection t σ) := by sorry
