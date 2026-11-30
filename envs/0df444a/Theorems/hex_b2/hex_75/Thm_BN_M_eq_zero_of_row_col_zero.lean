-- Prove2me | Theorems.hex_b2.hex_75.Thm_BN_M_eq_zero_of_row_col_zero
-- name    : BN.M_eq_zero_of_row_col_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:54:21.18701+00:00
-- url     : https://prove2.me/theorems/b275b994-067f-5391-b254-c9fd92135776
-- title:
--   BN: M eq zero of row col zero
-- statement:
--   A zero row and column of `X` remain zero in `M X`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L392-L413
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L392-L413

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

theorem BN.M_eq_zero_of_row_col_zero {X : Matrix n n ℝ} {i0 : n}
    (hrow : ∀ j, X i0 j = 0) (hcol : ∀ j, X j i0 = 0) (j : n) :
    M X i0 j = 0 := by sorry
