-- Prove2me | Theorems.hex_97.hex_30.Thm_BN_weightedLaplacian_eq_doubleSum
-- name    : BN.weightedLaplacian_eq_doubleSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:35:25.879022+00:00
-- url     : https://prove2.me/theorems/9730672c-ff46-5ae6-8db9-2ccb7f1a776c
-- title:
--   BN: weighted Laplacian eq double Sum
-- statement:
--   The BN construction uses the weighted Laplacian eq double Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2604-L2628
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2604-L2628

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

theorem BN.weightedLaplacian_eq_doubleSum {n : Type*} [Fintype n] [DecidableEq n]
    [LinearOrder n] (ℓ : n → n → ℝ) :
    weightedLaplacian ℓ =
      ∑ i, ∑ j,
        (if i < j then ℓ i j else 0) • vecMulVec (e i - e j) (e i - e j) := by sorry
