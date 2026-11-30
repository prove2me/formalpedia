-- Prove2me | Theorems.hex_b1.hex_6c.Thm_BN_ChiVec3Feasible_mem_image_param
-- name    : BN.ChiVec3Feasible.mem_image_param
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:18:38.225468+00:00
-- url     : https://prove2.me/theorems/b16c0091-1504-5366-b086-9cadecbb3f3a
-- title:
--   Chi Vec3 Feasible: mem image param
-- statement:
--   The Chi Vec3 Feasible construction uses the mem image param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L287-L293
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L287-L293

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

theorem BN.ChiVec3Feasible.mem_image_param {X : Matrix V V ℝ}
    (hX : ChiVec3Feasible G X) :
    X ∈ (fun p : (V → ℝ) × (V → ℝ) => vecMulVec p.1 p.1 + vecMulVec p.2 p.2) ''
      chiVec3Param G := by sorry
