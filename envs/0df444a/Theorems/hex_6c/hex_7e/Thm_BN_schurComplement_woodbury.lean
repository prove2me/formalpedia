-- Prove2me | Theorems.hex_6c.hex_7e.Thm_BN_schurComplement_woodbury
-- name    : BN.schurComplement_woodbury
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:24:05.569142+00:00
-- url     : https://prove2.me/theorems/6c7ea104-4dc9-5848-99b5-c20958825309
-- title:
--   BN: schur Complement woodbury
-- statement:
--   **SC08**, reduced coordinates. The Schur complement of `E` in `FFᵀ + L`
--   after block diagonalization of `L` equals
--   `L_red + 𝒰 (I + F_Eᵀ L_EE⁻¹ F_E)⁻¹ 𝒰ᵀ`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L107-L114
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L107-L114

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

theorem BN.schurComplement_woodbury {ε τ : Type*}
    [Fintype ε] [DecidableEq ε] [Fintype τ] [DecidableEq τ]
    (LEE : Matrix ε ε R) (Lred : Matrix τ τ R)
    (FE : Matrix ε κ R) (U : Matrix τ κ R)
    (hLEE : IsUnit LEE) (hW : IsUnit (1 + FEᵀ * LEE⁻¹ * FE)) :
    (Lred + U * Uᵀ) - U * FEᵀ * (LEE + FE * FEᵀ)⁻¹ * FE * Uᵀ =
      Lred + U * (1 + FEᵀ * LEE⁻¹ * FE)⁻¹ * Uᵀ := by sorry
