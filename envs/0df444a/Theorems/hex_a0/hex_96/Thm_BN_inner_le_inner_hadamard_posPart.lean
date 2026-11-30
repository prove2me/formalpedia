-- Prove2me | Theorems.hex_a0.hex_96.Thm_BN_inner_le_inner_hadamard_posPart
-- name    : BN.inner_le_inner_hadamard_posPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:50:58.204311+00:00
-- url     : https://prove2.me/theorems/a0962b91-2c37-5127-b2f3-d79f0f79f77a
-- title:
--   BN: inner le inner hadamard pos Part
-- statement:
--   **SP09.** If `B` is supported on the edges of `G` and entrywise nonnegative,
--   then pairing against `X` is dominated by pairing against `A_G ⊙ X₊`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L451-L465
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L451-L465

import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_45.hex_44.Def_BN_M_Main
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
set_option autoImplicit true
open BN
open Matrix Module WithLp Submodule
open scoped InnerProductSpace Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
variable [Nontrivial n]
variable {G : SimpleGraph n} [DecidableRel G.Adj]
omit [Nontrivial n]

theorem BN.inner_le_inner_hadamard_posPart {X : Matrix n n ℝ}
    (hnn : ∀ i j, 0 ≤ B i j) (hdiag : ∀ i, B i i = 0)
    (hsupp : ∀ i j, ¬ G.Adj i j → B i j = 0) :
    inner B X ≤ inner B (G.adjMatrix ℝ ⊙ posPart X) := by sorry
