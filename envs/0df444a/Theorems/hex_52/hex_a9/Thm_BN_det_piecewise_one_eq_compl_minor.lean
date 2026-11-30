-- Prove2me | Theorems.hex_52.hex_a9.Thm_BN_det_piecewise_one_eq_compl_minor
-- name    : BN.det_piecewise_one_eq_compl_minor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:36:52.351766+00:00
-- url     : https://prove2.me/theorems/52a98ef8-2956-56de-bb8a-84380e530c74
-- title:
--   BN: det piecewise one eq compl minor
-- statement:
--   EL05: deleting the same row and column subset contributes sign `+1`.
--   The leftover is the complementary principal minor, with no extra sign.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L662-L666
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L662-L666

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.det_piecewise_one_eq_compl_minor {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (S : Finset n) :
    (of (Sᶜ.piecewise A.row (1 : Matrix n n ℝ).row)).det =
      (A.submatrix (Subtype.val : {x // x ∈ Sᶜ} → n) Subtype.val).det := by sorry
