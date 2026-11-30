-- Prove2me | Theorems.hex_d6.hex_74.Thm_BN_extendByZeroT_add
-- name    : BN.extendByZeroT_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:15:52.357515+00:00
-- url     : https://prove2.me/theorems/d674a1f7-e7cf-5cd8-897c-0f2dff5dd480
-- title:
--   BN: extend By Zero T add
-- statement:
--   The BN construction uses the extend By Zero T add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2115-L2134
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2115-L2134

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

theorem BN.extendByZeroT_add (A B : Matrix (Fin p) (Fin p) ℝ) :
    extendByZeroT (k := k) (A + B) =
      extendByZeroT (k := k) A + extendByZeroT (k := k) B := by sorry
