-- Prove2me | Theorems.hex_96.hex_48.Thm_BN_extendByZeroT_smul
-- name    : BN.extendByZeroT_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:21:00.014076+00:00
-- url     : https://prove2.me/theorems/96483aa0-4a6f-444f-ae53-44ae5e73ce88
-- title:
--   BN: extend By Zero T smul
-- statement:
--   The BN construction uses the extend By Zero T smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2199-L2216
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2199-L2216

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

theorem BN.extendByZeroT_smul (c : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    extendByZeroT (k := k) (c • A) = c • extendByZeroT (k := k) A := by sorry
