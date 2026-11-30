-- Prove2me | Theorems.hex_68.hex_23.Thm_BN_matrix_theorem
-- name    : BN.matrix_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:57:11.302347+00:00
-- url     : https://prove2.me/theorems/6823479e-794f-506d-9757-4fb233e3f350
-- title:
--   BN: matrix theorem
-- statement:
--   **HP08.** `thm:matrix`: a closed half-plane of planar Gram vectors
--   makes `M` completely positive.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Main.lean#L24-L43
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Main.lean#L24-L43

import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Definitions.hex_45.hex_44.Def_BN_M_Main
set_option autoImplicit true
open Matrix
open BN
noncomputable section

theorem BN.matrix_theorem {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (z : n → Fin 2 → ℝ) {w : Fin 2 → ℝ} (hw : w ≠ 0)
    (hwz : ∀ i, 0 ≤ w ⬝ᵥ z i) :
    IsCompletelyPositive (M (gram z)) := by sorry
