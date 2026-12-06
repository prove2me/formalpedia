-- Prove2me | Theorems.hex_83.hex_53.Thm_OAI_Computability_BorderVNP_ProvedStretch_borderSize_eq_groundBorderSize
-- name    : OAI.Computability.BorderVNP.ProvedStretch.borderSize_eq_groundBorderSize
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-05T19:37:58.73945+00:00
-- url     : https://prove2.me/theorems/8353e373-fe15-5866-87eb-996b427fae60
-- title:
--   Geometric and ground-field border sizes agree over the algebraic closure
-- statement:
--   Let $K$ be a field and let $\bar K$ be its algebraic closure. For a polynomial $p$ over $\bar K$, the geometric border size $\operatorname{borderSize}_n(p)$ is the least gate count of a degree-$n$ coefficient vector in the Zariski closure of outputs of circuits with constants in $\bar K$. The ground-field border size $\operatorname{groundBorderSize}_n(p)$ is the same minimum for the Zariski closure of outputs of circuits whose constants lie in the ground field.
--
--   The theorem asserts that for the signed path-count polynomial $P^*_n$, after scalar extension to $\bar K$, the two minima agree:
--   $$
--   \operatorname{borderSize}_n\!\bigl(P^*_n\bigr)
--   =
--   \operatorname{groundBorderSize}_n\!\bigl(P^*_n\bigr).
--   $$
--   The reason is that $\bar K$ is infinite and algebraically closed, so extending scalars from $\bar K$ to an algebraic closure of $\bar K$ does not change the geometric image closure. This is the transfer used at the end of the proof of Theorem 3.2 to pass from the geometric border-size lower bound to the ground-field statement.
--
--   **Formalization Note.** This is the specialization of `OAI.Computability.BorderVNP.borderSize_eq_groundBorderSize` to `F = AlgebraicClosure K`, `d = n`, and `p = map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)`.
-- source:
--   OpenAI, An exponential bound for sunflowers (result family 379), OpenAI Math Release, November 24, 2026, Lean repository github.com/openai/math at commit 3344da5, file lean/OAI/Computability/BorderVNP/ModelGroundImage.lean, theorem borderSize_eq_groundBorderSize.

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace ProvedStretch

open Crossing Filter VPVNP MvPolynomial

theorem borderSize_eq_groundBorderSize (K : Type) [Field K] (n : ℕ) :
    borderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)) =
      groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)) := by
  sorry

end ProvedStretch

end BorderVNP
end Computability
end OAI
end
