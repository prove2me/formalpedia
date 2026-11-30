-- Prove2me | Theorems.hex_cd.hex_13.Thm_BN_isCompletelyPositive_of_submatrix_pad
-- name    : BN.isCompletelyPositive_of_submatrix_pad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:25:59.65579+00:00
-- url     : https://prove2.me/theorems/cd139684-e703-4f78-bc7e-1e144c67ae38
-- title:
--   BN: is Completely Positive of submatrix pad
-- statement:
--   Pad a CP matrix by zeros along the complement of an injection.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1991-L2056
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1991-L2056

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

theorem BN.isCompletelyPositive_of_submatrix_pad {ι n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} {D : Matrix ι ι ℝ} {e : ι → n}
    (he : Function.Injective e)
    (hCD : ∀ a b, C (e a) (e b) = D a b)
    (hzero : ∀ i, i ∉ Set.range e → ∀ j, C i j = 0)
    (hC : C.IsSymm) (hD : IsCompletelyPositive D) :
    IsCompletelyPositive C := by sorry
