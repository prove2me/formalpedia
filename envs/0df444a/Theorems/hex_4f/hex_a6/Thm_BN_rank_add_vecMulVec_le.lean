-- Prove2me | Theorems.hex_4f.hex_a6.Thm_BN_rank_add_vecMulVec_le
-- name    : BN.rank_add_vecMulVec_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:12:11.785483+00:00
-- url     : https://prove2.me/theorems/4fa68a15-9355-5373-8c65-9bb9e1b81d76
-- title:
--   BN: rank add vec Mul Vec le
-- statement:
--   The BN construction uses the rank add vec Mul Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L98-L118
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L98-L118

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

theorem BN.rank_add_vecMulVec_le (u v : V → ℝ) :
    (vecMulVec u u + vecMulVec v v).rank ≤ 2 := by sorry
