-- Prove2me | Theorems.hex_af.hex_a3.Thm_BN_SpectralSlice_lambdaMax_pos_of_ne_zero
-- name    : BN.SpectralSlice.lambdaMax_pos_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:49:28.087145+00:00
-- url     : https://prove2.me/theorems/afa3809a-9600-5e71-96a9-1f80a6e27ae2
-- title:
--   Spectral Slice: lambda Max pos of ne zero
-- statement:
--   The Spectral Slice construction uses the lambda Max pos of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L338-L365
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L338-L365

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
variable [Nontrivial n]
open BN.SpectralSlice
variable {hB : B.IsHermitian} {hnn : ∀ i j, 0 ≤ B i j}
variable (s : SpectralSlice hB hnn)

theorem BN.SpectralSlice.lambdaMax_pos_of_ne_zero (hB0 : B ≠ 0) : 0 < s.a := by sorry
