-- Prove2me | Theorems.hex_73.hex_ee.Thm_BN_exists_isMaxOn_inner_chiVec3
-- name    : BN.exists_isMaxOn_inner_chiVec3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:01:16.737782+00:00
-- url     : https://prove2.me/theorems/73ee2fc3-0f3f-513b-8836-a6e5e3123659
-- title:
--   BN: exists is Max On inner chi Vec3
-- statement:
--   **CG07.** The Frobenius objective attains its maximum on the feasible set.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L360-L366
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L360-L366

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

theorem BN.exists_isMaxOn_inner_chiVec3 [Nonempty V] :
    ∃ X, ChiVec3Feasible G X ∧
      IsMaxOn (fun X : Matrix V V ℝ => inner X X) {X | ChiVec3Feasible G X} X := by sorry
