-- Prove2me | Theorems.hex_d3.hex_c6.Thm_BN_fromThreeCols_sum
-- name    : BN.fromThreeCols_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:51.973403+00:00
-- url     : https://prove2.me/theorems/d3c62920-7f96-406a-9e6a-e2913943589c
-- title:
--   BN: from Three Cols sum
-- statement:
--   The BN construction uses the from Three Cols sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L61-L66
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L61-L66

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

theorem BN.fromThreeCols_sum {ι : Type*} (s : Finset ι)
    (f0 f1 f2 : ι → Fin 3 → ℝ) :
    fromThreeCols (∑ i ∈ s, f0 i) (∑ i ∈ s, f1 i) (∑ i ∈ s, f2 i) =
      ∑ i ∈ s, fromThreeCols (f0 i) (f1 i) (f2 i) := by sorry
