-- Prove2me | Theorems.hex_6f.hex_d5.Thm_BN_chiVec3Feasible_single
-- name    : BN.chiVec3Feasible_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:19:26.464194+00:00
-- url     : https://prove2.me/theorems/6fd5009d-befc-5173-bf1b-8050499141cf
-- title:
--   BN: chi Vec3 Feasible single
-- statement:
--   **CG07.** A standard-basis rank-one matrix is feasible after the
--   normalization (already equal to `1`).
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L311-L344
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L311-L344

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

theorem BN.chiVec3Feasible_single [Nonempty V] :
    ChiVec3Feasible G
      (vecMulVec (Pi.single (Classical.arbitrary V) (1 : ℝ))
        (Pi.single (Classical.arbitrary V) 1)) := by sorry
