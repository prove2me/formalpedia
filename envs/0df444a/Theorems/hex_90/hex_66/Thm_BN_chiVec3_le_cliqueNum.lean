-- Prove2me | Theorems.hex_90.hex_66.Thm_BN_chiVec3_le_cliqueNum
-- name    : BN.chiVec3_le_cliqueNum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:29:53.247164+00:00
-- url     : https://prove2.me/theorems/9066bd64-f619-5613-8d75-826ba14d2239
-- title:
--   BN: chi Vec3 le clique Num
-- statement:
--   **CG08.** Every feasible objective is `≤ ω(G)`, so the supremum is too.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L554-L559
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L554-L559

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

theorem BN.chiVec3_le_cliqueNum [Nonempty V] :
    chiVec3 G ≤ G.cliqueNum := by sorry
