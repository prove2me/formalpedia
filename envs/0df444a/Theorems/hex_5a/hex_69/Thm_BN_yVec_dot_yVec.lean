-- Prove2me | Theorems.hex_5a.hex_69.Thm_BN_yVec_dot_yVec
-- name    : BN.yVec_dot_yVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:31:05.424073+00:00
-- url     : https://prove2.me/theorems/5a697824-2e59-578f-b210-c7ff30c7b386
-- title:
--   BN: y Vec dot y Vec
-- statement:
--   The BN construction uses the y Vec dot y Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L234-L238
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L234-L238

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

theorem BN.yVec_dot_yVec (ρ x : Fin p → ℝ) (j ℓ : Fin p) :
    yVec ρ x j ⬝ᵥ yVec ρ x ℓ =
      Real.sqrt (ρ j) * Real.sqrt (ρ ℓ) * (x j * x ℓ + 1) := by sorry
