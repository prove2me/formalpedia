-- Prove2me | Theorems.hex_6c.hex_f7.Thm_PiNormality_ClearedMinor_cleared_det_exists
-- name    : PiNormality.ClearedMinor.cleared_det_exists
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:59:59.051478+00:00
-- url     : https://prove2.me/theorems/6cf7008c-5df5-569f-993d-19dbe7b78c06
-- title:
--   A Gaussian integer factor in the cleared determinant
-- statement:
--   Suppose all labels outside a finite exceptional set of size $s$ have integral cost at least $A$. For the $M$-row cleared minor with row offsets $r_i$, the determinant is $b^{((M-s)A-\sum_i r_i)_+}$ times a Gaussian integer, with differences interpreted in the natural numbers.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedMinor.lean#L91-L127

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

theorem PiNormality.ClearedMinor.cleared_det_exists {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t) :
    ∃ z : GaussianInt, (clearedMatrix (F := F) p q selection).det =
      ((b : ℂ) ^ ((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A -
        ∑ ρ : Row K v0 θ (logWeights q) H, rowOffset n ρ)) * (z : ℂ) := by sorry
