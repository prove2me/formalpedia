-- Prove2me | Theorems.hex_5a.hex_6c.Thm_BN_isSymm_adjMatrix_hadamard_posPart
-- name    : BN.isSymm_adjMatrix_hadamard_posPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:02:03.526144+00:00
-- url     : https://prove2.me/theorems/5a6cb410-58b3-5f54-9900-634a708d0b4f
-- title:
--   BN: is Symm adj Matrix hadamard pos Part
-- statement:
--   **CG04.** `A_G ⊙ X₊` is symmetric when `X` is.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L508-L510
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L508-L510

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

theorem BN.isSymm_adjMatrix_hadamard_posPart {X : Matrix V V ℝ} (hX : X.IsSymm) :
    (G.adjMatrix ℝ ⊙ posPart X).IsSymm := by sorry
