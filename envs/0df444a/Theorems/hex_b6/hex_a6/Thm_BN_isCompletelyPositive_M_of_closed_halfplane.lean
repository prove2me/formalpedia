-- Prove2me | Theorems.hex_b6.hex_a6.Thm_BN_isCompletelyPositive_M_of_closed_halfplane
-- name    : BN.isCompletelyPositive_M_of_closed_halfplane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:42:54.011633+00:00
-- url     : https://prove2.me/theorems/b6a6a394-11a9-55ef-b960-36e9c40fb2c8
-- title:
--   BN: is Completely Positive M of closed halfplane
-- statement:
--   **HP06.** Vectors in a closed half-plane: `M` of the Gram matrix is CP.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1206-L1237
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1206-L1237

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000

theorem BN.isCompletelyPositive_M_of_closed_halfplane (z : n → Fin 2 → ℝ)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) (hwz : ∀ i, 0 ≤ w ⬝ᵥ z i) :
    IsCompletelyPositive (M (gram z)) := by sorry
