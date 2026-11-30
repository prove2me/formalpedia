-- Prove2me | Theorems.hex_65.hex_17.Thm_BN_isCompletelyPositive_vecMulVec_add_smul_sub_single
-- name    : BN.isCompletelyPositive_vecMulVec_add_smul_sub_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:29:43.982418+00:00
-- url     : https://prove2.me/theorems/65178201-7950-4372-b9bd-312cdd7588a3
-- title:
--   BN: is Completely Positive vec Mul Vec add smul sub single
-- statement:
--   The BN construction uses the is Completely Positive vec Mul Vec add smul sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2442-L2472
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2442-L2472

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
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem BN.isCompletelyPositive_vecMulVec_add_smul_sub_single {p : n → ℝ} (hp : 0 ≤ p)
    {i j : n} (hij : i ≠ j) {h : ℝ} (h0 : 0 ≤ h) (hle : h ≤ p i * p j) :
    IsCompletelyPositive
      (vecMulVec p p + h • vecMulVec (e i - e j) (e i - e j)) := by sorry
