-- Prove2me | Theorems.hex_9c.hex_14.Thm_PiNormality_ClearedRows_selectedMinor_expansion
-- name    : PiNormality.ClearedRows.selectedMinor_expansion
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:11.517721+00:00
-- url     : https://prove2.me/theorems/9c14c757-12d5-5d1a-a58f-ede8916f8368
-- title:
--   Common label expansion for the entries of a selected minor
-- statement:
--   For denominators of the form $b^{n_i}$, each scaled entry of a selected interpolation minor is a finite sum over exponent and degree labels. The row scalar contains a prescribed power of $b$, while the column dependence is confined to the vector coordinate.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedRows.lean#L328-L359

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows
open PiNormality.ClearedRows

theorem PiNormality.ClearedRows.selectedMinor_expansion {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (ρ σ : Row K v0 θ (logWeights q) H) :
    (denominator q (fun i => truncationOrders q F v0 i - 1) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ) =
    ∑ a ∈ labels (logWeights q) H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1),
      ((b : ℂ) ^ (cost n a - cost n (fun i => ρ.2.1 i.succ)) *
        clearedScalar (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
          (fun i => ρ.2.1 i.succ) (ρ.2.1 0) a l) *
        vectorCoordinate p ρ.1.val a l ((selection σ).1 0) (fun i => (selection σ).1 i.succ) := by sorry
