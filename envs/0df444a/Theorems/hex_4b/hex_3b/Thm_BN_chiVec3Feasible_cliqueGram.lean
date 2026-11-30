-- Prove2me | Theorems.hex_4b.hex_3b.Thm_BN_chiVec3Feasible_cliqueGram
-- name    : BN.chiVec3Feasible_cliqueGram
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:21:16.25478+00:00
-- url     : https://prove2.me/theorems/4b3bae65-83ec-5b79-a3d5-58c3f8eb6b78
-- title:
--   BN: chi Vec3 Feasible clique Gram
-- statement:
--   **CG09.** The clique Gram matrix is feasible.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L441-L452
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L441-L452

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

theorem BN.chiVec3Feasible_cliqueGram {s : Finset V} (hs : G.IsClique (s : Set V))
    (hne : s.Nonempty) :
    ChiVec3Feasible G (cliqueGram s) := by sorry
