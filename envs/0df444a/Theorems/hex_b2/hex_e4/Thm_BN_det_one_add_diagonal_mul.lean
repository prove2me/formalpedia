-- Prove2me | Theorems.hex_b2.hex_e4.Thm_BN_det_one_add_diagonal_mul
-- name    : BN.det_one_add_diagonal_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:16.752953+00:00
-- url     : https://prove2.me/theorems/b2e47ed9-98c2-4366-8de2-0a906b716089
-- title:
--   BN: det one add diagonal mul
-- statement:
--   The BN construction uses the det one add diagonal mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L387-L429
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L387-L429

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

theorem BN.det_one_add_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (M : Matrix n n ℝ) :
    (1 + diagonal d * M).det =
      ∑ s : Finset n, (∏ i ∈ s, d i) *
        (M.submatrix (↑) (↑) : Matrix s s ℝ).det := by sorry
