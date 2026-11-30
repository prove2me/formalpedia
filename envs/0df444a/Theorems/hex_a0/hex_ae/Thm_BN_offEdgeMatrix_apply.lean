-- Prove2me | Theorems.hex_a0.hex_ae.Thm_BN_offEdgeMatrix_apply
-- name    : BN.offEdgeMatrix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:40:43.263349+00:00
-- url     : https://prove2.me/theorems/a0ae1ed1-b5d0-5994-9c4a-adbc395e53f4
-- title:
--   BN: off Edge Matrix apply
-- statement:
--   The BN construction uses the off Edge Matrix apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L48-L56
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L48-L56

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

theorem BN.offEdgeMatrix_apply (i j : V) :
    offEdgeMatrix G i j = if G.Adj i j then (0 : ℝ) else 1 := by sorry
