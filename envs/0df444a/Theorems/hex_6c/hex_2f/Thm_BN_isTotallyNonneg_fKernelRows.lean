-- Prove2me | Theorems.hex_6c.hex_2f.Thm_BN_isTotallyNonneg_fKernelRows
-- name    : BN.isTotallyNonneg_fKernelRows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:10.072308+00:00
-- url     : https://prove2.me/theorems/6c2f338e-7228-40f9-812d-89cbeda24a78
-- title:
--   BN: is Totally Nonneg f Kernel Rows
-- statement:
--   The BN construction uses the is Totally Nonneg f Kernel Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L345-L349
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L345-L349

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

theorem BN.isTotallyNonneg_fKernelRows (x : ℝ) (hx : 0 ≤ x)
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i) :
    IsTotallyNonneg (fKernelRows t x) := by sorry
