-- Prove2me | Theorems.hex_98.hex_d9.Thm_BN_fromThreeCols_eq_D_add_sum
-- name    : BN.fromThreeCols_eq_D_add_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:43.12254+00:00
-- url     : https://prove2.me/theorems/98d95b44-a4bb-47f9-8b50-c001a9572390
-- title:
--   BN: from Three Cols eq D add sum
-- statement:
--   The BN construction uses the from Three Cols eq D add sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L153-L165
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L153-L165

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

theorem BN.fromThreeCols_eq_D_add_sum (x : ℝ) :
    fromThreeCols (𝒜 t q *ᵥ Pi.single 0 1) (𝒜 t q *ᵥ Pi.single 1 1) (bhat t q x) =
      D x + ∑ i, q i • vecMulVec (v (t i)) (cVec (t i) x) := by sorry
