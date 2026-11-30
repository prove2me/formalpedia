-- Prove2me | Theorems.hex_9c.hex_8b.Thm_BN_inner_adjMatrix_hadamard_self_nonneg
-- name    : BN.inner_adjMatrix_hadamard_self_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:26:05.406881+00:00
-- url     : https://prove2.me/theorems/9c8b3dea-a4af-5139-9a3b-d18776f3eaa3
-- title:
--   BN: inner adj Matrix hadamard self nonneg
-- statement:
--   The BN construction uses the inner adj Matrix hadamard self nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L506-L511
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L506-L511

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

theorem BN.inner_adjMatrix_hadamard_self_nonneg (X : Matrix V V ℝ) :
    0 ≤ inner (G.adjMatrix ℝ) (X ⊙ X) := by sorry
