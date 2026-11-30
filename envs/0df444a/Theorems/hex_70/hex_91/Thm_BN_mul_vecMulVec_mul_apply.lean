-- Prove2me | Theorems.hex_70.hex_91.Thm_BN_mul_vecMulVec_mul_apply
-- name    : BN.mul_vecMulVec_mul_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:54:53.564989+00:00
-- url     : https://prove2.me/theorems/7091f1d2-bf32-5d68-a42e-67372aac644d
-- title:
--   BN: mul vec Mul Vec mul apply
-- statement:
--   Expand `(A * wwᵀ * C) j ℓ` without unfolding the index type of `w`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1337-L1355
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1337-L1355

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.mul_vecMulVec_mul_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (w : n → ℝ) (C : Matrix n m ℝ) (j ℓ : m) :
    (A * vecMulVec w w * C) j ℓ =
      (∑ a, A j a * w a) * (∑ b, w b * C b ℓ) := by sorry
