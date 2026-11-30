-- Prove2me | Theorems.hex_76.hex_2f.Thm_BN_vecMulVec_mulVec
-- name    : BN.vecMulVec_mulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:45:28.138457+00:00
-- url     : https://prove2.me/theorems/762f10a3-6f6f-5285-8577-70c7b42b60ea
-- title:
--   BN: vec Mul Vec mul Vec
-- statement:
--   The BN construction uses the vec Mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L53-L60
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L53-L60

import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_45.hex_44.Def_BN_M_Main
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
set_option autoImplicit true
open BN
open Matrix Module WithLp Submodule
open scoped InnerProductSpace Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}

theorem BN.vecMulVec_mulVec (u v x : n → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by sorry
