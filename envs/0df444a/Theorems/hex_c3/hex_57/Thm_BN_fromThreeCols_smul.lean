-- Prove2me | Theorems.hex_c3.hex_57.Thm_BN_fromThreeCols_smul
-- name    : BN.fromThreeCols_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:11:26.600872+00:00
-- url     : https://prove2.me/theorems/c357c263-f354-50cf-8e2c-690e090975d9
-- title:
--   BN: from Three Cols smul
-- statement:
--   The BN construction uses the from Three Cols smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L56-L59
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L56-L59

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

theorem BN.fromThreeCols_smul (c : ℝ) (u0 u1 u2 : Fin 3 → ℝ) :
    fromThreeCols (c • u0) (c • u1) (c • u2) = c • fromThreeCols u0 u1 u2 := by sorry
