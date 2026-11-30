-- Prove2me | Theorems.hex_a7.hex_0c.Thm_BN_adjMatrix_hadamard_posPart_eq_zero_of_not_adj
-- name    : BN.adjMatrix_hadamard_posPart_eq_zero_of_not_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:06:18.239132+00:00
-- url     : https://prove2.me/theorems/a70c7a11-352f-5098-af17-e236e6f7fc5b
-- title:
--   BN: adj Matrix hadamard pos Part eq zero of not adj
-- statement:
--   **CG04.** `A_G ⊙ X₊` vanishes off the edges of `G`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L524-L527
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L524-L527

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

theorem BN.adjMatrix_hadamard_posPart_eq_zero_of_not_adj
    {X : Matrix V V ℝ} {i j : V} (hij : ¬ G.Adj i j) :
    (G.adjMatrix ℝ ⊙ posPart X) i j = 0 := by sorry
