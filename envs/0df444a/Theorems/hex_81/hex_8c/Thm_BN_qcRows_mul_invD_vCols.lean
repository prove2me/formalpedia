-- Prove2me | Theorems.hex_81.hex_8c.Thm_BN_qcRows_mul_invD_vCols
-- name    : BN.qcRows_mul_invD_vCols
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:42.941455+00:00
-- url     : https://prove2.me/theorems/818c5772-77cc-56e4-854b-a37f8b2dd54e
-- title:
--   BN: qc Rows mul inv D v Cols
-- statement:
--   The BN construction uses the qc Rows mul inv D v Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L189-L203
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L189-L203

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

theorem BN.qcRows_mul_invD_vCols (x : ℝ) :
    qcRows t q x * (D x)⁻¹ * vCols t = diagonal q * W t x := by sorry
