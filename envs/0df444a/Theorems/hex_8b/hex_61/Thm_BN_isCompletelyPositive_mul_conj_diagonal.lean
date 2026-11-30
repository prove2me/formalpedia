-- Prove2me | Theorems.hex_8b.hex_61.Thm_BN_isCompletelyPositive_mul_conj_diagonal
-- name    : BN.isCompletelyPositive_mul_conj_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:13:04.523716+00:00
-- url     : https://prove2.me/theorems/8b619f27-52c2-5d40-a63b-d80fb93b0d30
-- title:
--   BN: is Completely Positive mul conj diagonal
-- statement:
--   The BN construction uses the is Completely Positive mul conj diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1961-L1976
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1961-L1976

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

theorem BN.isCompletelyPositive_mul_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsCompletelyPositive C) {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    IsCompletelyPositive fun i j => d i * C i j * d j := by sorry
