-- Prove2me | Theorems.hex_bf.hex_a7.Thm_QuantumParallelRepetition_exactGlobalHistoryVector_norm
-- name    : QuantumParallelRepetition.exactGlobalHistoryVector_norm
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-10T03:15:37.753302+00:00
-- url     : https://prove2.me/theorems/bfa738b4-fc5a-40f7-9a6e-a2a980c8f0c2
-- title:
--   Tagging a local block into the global history space preserves the norm
-- statement:
--   Fix a game $G$, a number of repetitions $n$, a strategy $S$ for $G^{n}$, and a conditioned set $D \subseteq [n]$. To each *history flag* $r$ — a seed on the remaining coordinates, a revealed history for that seed, and answer tuples for Alice and Bob on $D$ — is attached a finite local index set $I_r$, consisting of a padding point together with the Alice-side and Bob-side lift indices determined by $r$; the global index set is the disjoint union $I = \{\ast\} \sqcup \coprod_{r} I_r$. Embedding a bipartite vector at level $r$ into the global space places it in the $r$-tagged diagonal block: the image of $z \in \mathbb{C}^{I_r \times I_r}$ equals $z$ on pairs of indices both tagged by $r$ and vanishes on all other pairs. The theorem states that this embedding is norm preserving,
--   $$\big\| \iota_r(z) \big\| = \|z\| ,$$
--   so that the local bipartite states of the different histories sit inside one common global space as mutually orthogonal isometric copies.
-- source:
--   OpenAI, ten-proofs, QuantumParallelRepetition.lean, https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/QuantumParallelRepetition.lean#L29147-L29155

import Definitions.hex_29.hex_66.Def_quantum_parallel_repetition_game
import Definitions.hex_eb.hex_43.Def_qpr_core_17
import Theorems.hex_6f.hex_c9.Thm_QuantumParallelRepetition_exactAlicePurificationFamily_posSemidef
import Theorems.hex_df.hex_dd.Thm_QuantumParallelRepetition_exactBobPurificationFamily_posSemidef
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

open QuantumParallelRepetition
open scoped ComplexOrder Matrix BigOperators InnerProductSpace
open Complex Matrix Finset
open scoped BigOperators Kronecker ComplexOrder MatrixOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Classical.propDecidable
variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem QuantumParallelRepetition.exactGlobalHistoryVector_norm
    (G : Game X Y A B) (n : ℕ) (S : Strategy (G.repeat n))
    (D : Finset (Fin n))
    (r : ExactHistoryFlag X Y A B D)
    (z : EuclideanSpace ℂ
      (ExactPaddedLocalIndex G n S D r ×
        ExactPaddedLocalIndex G n S D r)) :
    ‖exactGlobalHistoryVector G n S D r z‖ = ‖z‖ := by sorry
