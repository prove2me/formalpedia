-- Prove2me | Theorems.hex_cd.hex_91.Thm_BN_vecMulVec_sub_self
-- name    : BN.vecMulVec_sub_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:27:53.447131+00:00
-- url     : https://prove2.me/theorems/cd910d57-09f6-52b6-b2a3-38a7ffc1e16b
-- title:
--   BN: vec Mul Vec sub self
-- statement:
--   The BN construction uses the vec Mul Vec sub self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2332-L2336
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2332-L2336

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

theorem BN.vecMulVec_sub_self (x y : n → ℝ) :
    vecMulVec (x - y) (x - y) =
      vecMulVec x x - vecMulVec x y - vecMulVec y x + vecMulVec y y := by sorry
