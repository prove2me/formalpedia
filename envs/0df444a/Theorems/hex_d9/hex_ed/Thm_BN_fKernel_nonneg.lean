-- Prove2me | Theorems.hex_d9.hex_ed.Thm_BN_fKernel_nonneg
-- name    : BN.fKernel_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:33:29.087654+00:00
-- url     : https://prove2.me/theorems/d9edd044-bc1e-5689-8470-3f5cdb1f338a
-- title:
--   BN: f Kernel nonneg
-- statement:
--   The BN construction uses the f Kernel nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L273-L278
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L273-L278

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

theorem BN.fKernel_nonneg {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 ≤ fKernel x t := by sorry
