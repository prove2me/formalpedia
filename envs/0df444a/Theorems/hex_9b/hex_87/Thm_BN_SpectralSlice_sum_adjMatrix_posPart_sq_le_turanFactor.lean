-- Prove2me | Theorems.hex_9b.hex_87.Thm_BN_SpectralSlice_sum_adjMatrix_posPart_sq_le_turanFactor
-- name    : BN.SpectralSlice.sum_adjMatrix_posPart_sq_le_turanFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:50:17.801008+00:00
-- url     : https://prove2.me/theorems/9b878179-9b59-511a-a07c-612941d057f8
-- title:
--   Spectral Slice: sum adj Matrix pos Part sq le turan Factor
-- statement:
--   **SP08.** Completely positive Motzkin–Straus on `M s.X`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L420-L438
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L420-L438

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

theorem BN.SpectralSlice.sum_adjMatrix_posPart_sq_le_turanFactor {G : SimpleGraph n} [DecidableRel G.Adj] :
    ∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart s.X i j) ^ 2 ≤ turanFactor G * F hB := by sorry
