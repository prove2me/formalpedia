-- Prove2me | Theorems.hex_9f.hex_04.Thm_BN_M_submatrix_eq_of_zero_outside
-- name    : BN.M_submatrix_eq_of_zero_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:12:03.965469+00:00
-- url     : https://prove2.me/theorems/9f0491ac-9470-5d04-b08a-02a5e04119c2
-- title:
--   BN: M submatrix eq of zero outside
-- statement:
--   If `X` is symmetric and vanishes off the image of an injection `e`, then
--   `M` commutes with taking the principal submatrix along `e`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L478-L500
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L478-L500

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.M_submatrix_eq_of_zero_outside {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {X : Matrix n n ℝ} (hX : X.IsSymm) {e : ι → n} (he : Function.Injective e)
    (hzero : ∀ i, i ∉ Set.range e → ∀ j, X i j = 0) :
    (M X).submatrix e e = M (X.submatrix e e) := by sorry
