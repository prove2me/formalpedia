-- Prove2me | Theorems.hex_64.hex_6c.Thm_BN_M_eq_configF_mul_transpose_add_configL
-- name    : BN.M_eq_configF_mul_transpose_add_configL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:15:28.772233+00:00
-- url     : https://prove2.me/theorems/646ceb48-19be-5ffd-b0b6-9e33d813f123
-- title:
--   BN: M eq config F mul transpose add config L
-- statement:
--   The BN construction uses the M eq config F mul transpose add config L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L633-L685
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L633-L685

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

theorem BN.M_eq_configF_mul_transpose_add_configL (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) :
    M (Xconfig s t ρ x) =
      configF s t ρ x * (configF s t ρ x)ᵀ + configL s t ρ x := by sorry
