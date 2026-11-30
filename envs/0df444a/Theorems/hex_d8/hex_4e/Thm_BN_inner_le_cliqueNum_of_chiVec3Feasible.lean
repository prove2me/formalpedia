-- Prove2me | Theorems.hex_d8.hex_4e.Thm_BN_inner_le_cliqueNum_of_chiVec3Feasible
-- name    : BN.inner_le_cliqueNum_of_chiVec3Feasible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:30:12.475792+00:00
-- url     : https://prove2.me/theorems/d84e5ad1-bcdf-4bfb-a684-942ad002179c
-- title:
--   BN: inner le clique Num of chi Vec3 Feasible
-- statement:
--   A feasible matrix has Frobenius mass at most `ω(G)`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L530-L551
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L530-L551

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

theorem BN.inner_le_cliqueNum_of_chiVec3Feasible [Nonempty V] {X : Matrix V V ℝ}
    (hX : ChiVec3Feasible G X) :
    inner X X ≤ G.cliqueNum := by sorry
