-- Prove2me | Theorems.hex_83.hex_53.Thm_BN_isCompact_chiVec3FeasibleSet
-- name    : BN.isCompact_chiVec3FeasibleSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:44:23.04073+00:00
-- url     : https://prove2.me/theorems/83532027-f1e6-5689-b1e4-4cf89b0a04ae
-- title:
--   BN: is Compact chi Vec3 Feasible Set
-- statement:
--   **CG07.** The feasible set is compact.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L351-L353
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L351-L353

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

theorem BN.isCompact_chiVec3FeasibleSet : IsCompact {X : Matrix V V ℝ | ChiVec3Feasible G X} := by sorry
