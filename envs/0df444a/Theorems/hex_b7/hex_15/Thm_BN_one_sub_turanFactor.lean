-- Prove2me | Theorems.hex_b7.hex_15.Thm_BN_one_sub_turanFactor
-- name    : BN.one_sub_turanFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:27:30.075301+00:00
-- url     : https://prove2.me/theorems/b7153f9d-e8d4-507c-8de5-49d90767aeb0
-- title:
--   BN: one sub turan Factor
-- statement:
--   The BN construction uses the one sub turan Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L525-L527
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L525-L527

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

theorem BN.one_sub_turanFactor :
    1 - turanFactor G = 1 / (G.cliqueNum : ℝ) := by sorry
