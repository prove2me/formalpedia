-- Prove2me | Theorems.hex_da.hex_b4.Thm_BN_schurComplement_diag_add_mul
-- name    : BN.schurComplement_diag_add_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:24:01.764208+00:00
-- url     : https://prove2.me/theorems/dab4f375-030d-536f-ad23-be3a61b2593c
-- title:
--   BN: schur Complement diag add mul
-- statement:
--   After replacing `L` by `diag(L_EE, L_red)`, the Schur complement of `E` in
--   `FFᵀ + L` is `L_red + 𝒰 (I - F_Eᵀ (L_EE + F_E F_Eᵀ)⁻¹ F_E) 𝒰ᵀ`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L96-L102
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L96-L102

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

theorem BN.schurComplement_diag_add_mul {ε τ : Type*} [Fintype ε] [DecidableEq ε]
    (Lred : Matrix τ τ R) (U : Matrix τ κ R) (FE : Matrix ε κ R)
    (A : Matrix ε ε R) :
    (Lred + U * Uᵀ) - U * FEᵀ * A⁻¹ * FE * Uᵀ =
      Lred + U * ((1 : Matrix κ κ R) - FEᵀ * A⁻¹ * FE) * Uᵀ := by sorry
