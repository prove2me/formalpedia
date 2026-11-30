-- Prove2me | Theorems.hex_d4.hex_60.Thm_BN_sqRows_eq_scale
-- name    : BN.sqRows_eq_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:56.124866+00:00
-- url     : https://prove2.me/theorems/d460fc05-2d2a-5abb-9259-a44024cf8f06
-- title:
--   BN: sq Rows eq scale
-- statement:
--   The BN construction uses the sq Rows eq scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L351-L357
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L351-L357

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

theorem BN.sqRows_eq_scale :
    sqRows t =
      convexRowMatrix (fun s : ℝ ↦ s ^ 2) t * diagonal (![(1 : ℝ), 2, 1]) := by sorry
