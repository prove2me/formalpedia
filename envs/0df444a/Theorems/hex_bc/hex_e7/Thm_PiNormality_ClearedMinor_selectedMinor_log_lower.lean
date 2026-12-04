-- Prove2me | Theorems.hex_bc.hex_e7.Thm_PiNormality_ClearedMinor_selectedMinor_log_lower
-- name    : PiNormality.ClearedMinor.selectedMinor_log_lower
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:03.231124+00:00
-- url     : https://prove2.me/theorems/bce719e3-cb9f-5e31-852d-d1a67b0ff263
-- title:
--   A logarithmic lower bound for a selected minor
-- statement:
--   For a nonzero selected determinant with denominators that are powers of one base, the common power dividing the cleared determinant gives a logarithmic lower bound. Undoing the clearing subtracts the logarithms of the common denominators and the column costs.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedMinor.lean#L158-L229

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

theorem PiNormality.ClearedMinor.selectedMinor_log_lower {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    (((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A : ℕ) : ℝ) * Real.log b -
      (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) *
        Real.log (denominator q (fun i => truncationOrders q F v0 i - 1) H) - columnCost q selection ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ := by sorry
