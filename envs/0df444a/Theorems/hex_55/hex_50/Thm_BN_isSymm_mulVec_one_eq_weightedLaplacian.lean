-- Prove2me | Theorems.hex_55.hex_50.Thm_BN_isSymm_mulVec_one_eq_weightedLaplacian
-- name    : BN.isSymm_mulVec_one_eq_weightedLaplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:22:14.497716+00:00
-- url     : https://prove2.me/theorems/55502b4b-731e-5443-96f1-d3dae4fb901e
-- title:
--   BN: is Symm mul Vec one eq weighted Laplacian
-- statement:
--   The BN construction uses the is Symm mul Vec one eq weighted Laplacian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1603-L1665
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1603-L1665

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

theorem BN.isSymm_mulVec_one_eq_weightedLaplacian
    {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix n n ℝ) (hA : A.IsSymm) (h1 : A *ᵥ (1 : n → ℝ) = 0) :
    A = ∑ p, ∑ q,
      (if p < q then -(A p q) else 0) • vecMulVec (e p - e q) (e p - e q) := by sorry
