-- Prove2me | Theorems.hex_c7.hex_64.Thm_BN_isCompletelyPositive_M_of_nonneg_inners
-- name    : BN.isCompletelyPositive_M_of_nonneg_inners
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:41:53.885124+00:00
-- url     : https://prove2.me/theorems/c764020d-328c-5d4b-8c7f-3ccb1a61ad6a
-- title:
--   BN: is Completely Positive M of nonneg inners
-- statement:
--   **HP01.** If all planar inner products are nonnegative, then `M` of the
--   Gram matrix is completely positive.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L263-L281
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L263-L281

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

theorem BN.isCompletelyPositive_M_of_nonneg_inners (z : n → Fin 2 → ℝ)
    (hnn : ∀ i j, 0 ≤ z i ⬝ᵥ z j) :
    IsCompletelyPositive (M (gram z)) := by sorry
