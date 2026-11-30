-- Prove2me | Theorems.hex_a8.hex_63.Thm_BN_vCols_mul_qcRows
-- name    : BN.vCols_mul_qcRows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:28:56.129344+00:00
-- url     : https://prove2.me/theorems/a863e7c8-c023-5018-9386-7db3fd7025f3
-- title:
--   BN: v Cols mul qc Rows
-- statement:
--   The BN construction uses the v Cols mul qc Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L181-L187
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L181-L187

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

theorem BN.vCols_mul_qcRows (x : ℝ) :
    vCols t * qcRows t q x = ∑ i, q i • vecMulVec (v (t i)) (cVec (t i) x) := by sorry
