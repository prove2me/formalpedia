-- Prove2me | Theorems.hex_b0.hex_32.Thm_BN_FF_y_y
-- name    : BN.FF_y_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:38:07.069672+00:00
-- url     : https://prove2.me/theorems/b0322322-88ec-5de5-a834-d6e645bb1233
-- title:
--   BN: FF y y
-- statement:
--   The BN construction uses the FF y y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L535-L540
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L535-L540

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

theorem BN.FF_y_y (j ℓ : Fin p) :
    (configF s t ρ x * (configF s t ρ x)ᵀ) (idxY j) (idxY ℓ) =
      ρ j * ρ ℓ * (1 + x j * x ℓ) ^ 2 := by sorry
