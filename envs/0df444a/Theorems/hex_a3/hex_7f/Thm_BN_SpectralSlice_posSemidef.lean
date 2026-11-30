-- Prove2me | Theorems.hex_a3.hex_7f.Thm_BN_SpectralSlice_posSemidef
-- name    : BN.SpectralSlice.posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:46:06.233134+00:00
-- url     : https://prove2.me/theorems/a37fdf67-2e32-5ef3-938a-bad04bad1f88
-- title:
--   Spectral Slice: pos Semidef
-- statement:
--   **SP04.** The spectral slice is positive semidefinite.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L266-L272
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L266-L272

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
import Theorems.hex_d8.hex_bd.Thm_BN_IsCompletelyPositive_posSemidef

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

theorem BN.SpectralSlice.posSemidef : s.X.PosSemidef := by sorry
