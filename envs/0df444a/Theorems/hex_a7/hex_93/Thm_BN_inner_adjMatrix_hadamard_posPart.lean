-- Prove2me | Theorems.hex_a7.hex_93.Thm_BN_inner_adjMatrix_hadamard_posPart
-- name    : BN.inner_adjMatrix_hadamard_posPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:07:03.798184+00:00
-- url     : https://prove2.me/theorems/a7938006-6ca4-5f02-9994-945537b02f7c
-- title:
--   BN: inner adj Matrix hadamard pos Part
-- statement:
--   **CG04.** On this support, `⟨B, X⟩ = ⟨B, B⟩`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L530-L538
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L530-L538

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem BN.inner_adjMatrix_hadamard_posPart [Fintype V] (X : Matrix V V ℝ) :
    inner (G.adjMatrix ℝ ⊙ posPart X) X =
      inner (G.adjMatrix ℝ ⊙ posPart X) (G.adjMatrix ℝ ⊙ posPart X) := by sorry
