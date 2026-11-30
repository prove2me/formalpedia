-- Prove2me | Theorems.hex_53.hex_3c.Thm_BN_IsTotallyNonneg_det_principal
-- name    : BN.IsTotallyNonneg.det_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:15.78006+00:00
-- url     : https://prove2.me/theorems/533c3b77-61e4-42b7-87d5-e4a5bc403977
-- title:
--   Is Totally Nonneg: det principal
-- statement:
--   The Is Totally Nonneg construction uses the det principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L431-L445
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L431-L445

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.IsTotallyNonneg.det_principal {n : Type*} [LinearOrder n] [Fintype n]
    {A : Matrix n n ℝ} (hA : IsTotallyNonneg A) (s : Finset n) :
    0 ≤ (A.submatrix (↑) (↑) : Matrix s s ℝ).det := by sorry
