-- Prove2me | Theorems.hex_da.hex_cf.Thm_BN_sum_diag_sq_le_inner_offEdgeMatrix
-- name    : BN.sum_diag_sq_le_inner_offEdgeMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:03.91142+00:00
-- url     : https://prove2.me/theorems/dacfd44f-11d0-534c-951d-9d74768ac126
-- title:
--   BN: sum diag sq le inner off Edge Matrix
-- statement:
--   The mass on the diagonal is at most the off-edge normalization.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L68-L77
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L68-L77

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem BN.sum_diag_sq_le_inner_offEdgeMatrix (X : Matrix V V ℝ) :
    ∑ i, X i i ^ 2 ≤ inner (offEdgeMatrix G) (X ⊙ X) := by sorry
