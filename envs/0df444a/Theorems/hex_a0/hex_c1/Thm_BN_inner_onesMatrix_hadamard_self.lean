-- Prove2me | Theorems.hex_a0.hex_c1.Thm_BN_inner_onesMatrix_hadamard_self
-- name    : BN.inner_onesMatrix_hadamard_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:07:53.728702+00:00
-- url     : https://prove2.me/theorems/a0c141bc-528c-58f3-9787-7b0470ff4ffb
-- title:
--   BN: inner ones Matrix hadamard self
-- statement:
--   The BN construction uses the inner ones Matrix hadamard self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L58-L60
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L58-L60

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

theorem BN.inner_onesMatrix_hadamard_self (X : Matrix V V ℝ) :
    inner (onesMatrix (V := V)) (X ⊙ X) = inner X X := by sorry
