-- Prove2me | Theorems.hex_b6.hex_0a.Thm_BN_inner_adjMatrix_hadamard_posPart_self
-- name    : BN.inner_adjMatrix_hadamard_posPart_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:07:10.456354+00:00
-- url     : https://prove2.me/theorems/b60a2e76-7afa-5d9c-a155-dcc1aeb006bc
-- title:
--   BN: inner adj Matrix hadamard pos Part self
-- statement:
--   Adjacency entries are 0-1, so `A ⊙ X₊` has the same Frobenius mass as the
--   weighted sum of squared positive parts.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L542-L552
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L542-L552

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

theorem BN.inner_adjMatrix_hadamard_posPart_self [Fintype V] (X : Matrix V V ℝ) :
    inner (G.adjMatrix ℝ ⊙ posPart X) (G.adjMatrix ℝ ⊙ posPart X) =
      ∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart X i j) ^ 2 := by sorry
