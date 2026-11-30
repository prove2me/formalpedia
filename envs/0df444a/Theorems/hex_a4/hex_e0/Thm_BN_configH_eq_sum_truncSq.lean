-- Prove2me | Theorems.hex_a4.hex_e0.Thm_BN_configH_eq_sum_truncSq
-- name    : BN.configH_eq_sum_truncSq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:57.838215+00:00
-- url     : https://prove2.me/theorems/a4e05ebe-b0f0-52b6-805f-493299723ebd
-- title:
--   BN: config H eq sum trunc Sq
-- statement:
--   The BN construction uses the config H eq sum trunc Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L268-L270
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L268-L270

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

theorem BN.configH_eq_sum_truncSq (t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) :
    configH t ρ x i = ∑ j, ρ j * truncSq (t i) (x j) := by sorry
