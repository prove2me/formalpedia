-- Prove2me | Theorems.hex_a1.hex_56.Thm_BN_fKernel_convexOn
-- name    : BN.fKernel_convexOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:34:07.529347+00:00
-- url     : https://prove2.me/theorems/a156326b-06f3-54c8-8bbe-451e9b2229aa
-- title:
--   BN: f Kernel convex On
-- statement:
--   The BN construction uses the f Kernel convex On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L280-L321
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L280-L321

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

theorem BN.fKernel_convexOn {x : ℝ} (hx : 0 ≤ x) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fKernel x) := by sorry
