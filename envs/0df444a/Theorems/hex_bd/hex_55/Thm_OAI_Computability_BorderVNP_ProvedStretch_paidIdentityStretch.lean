-- Prove2me | Theorems.hex_bd.hex_55.Thm_OAI_Computability_BorderVNP_ProvedStretch_paidIdentityStretch
-- name    : OAI.Computability.BorderVNP.ProvedStretch.paidIdentityStretch
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-05T19:37:57.940036+00:00
-- url     : https://prove2.me/theorems/bd55f686-7218-5c24-8ba3-4e9ea2a567b6
-- title:
--   Border-size stretch from a paid antipodal identity (Theorem 3.2, paid-identity form)
-- statement:
--   Let $K$ be a field of characteristic $q$ and let $\bar K$ be its algebraic closure. For $D\ge 2$ and $m>0$, let $G$ be a paid identity for the antipodal tensor of format $D$ and length $m$ over $\bar K$: a finite exact identity with a uniform wire-length cap and a strict selector-cost saving. The theorem asserts that every such paid identity forces a superpolynomial lower bound on the border size of the signed path-count polynomial $P^*_n$:
--   $$
--   \exists \varepsilon>0\ \text{such that}\quad
--   2^{n^\varepsilon}\le \operatorname{borderSize}_n\!\bigl(P^*_n\bigr)
--   \quad\text{for all sufficiently large }n.
--   $$
--   The exponent $\varepsilon$ may depend on the paid identity, but not on $n$. This is the paid-identity form of Theorem 3.2; it is the statement `Rate.PrimeFieldStretch K` in the source, before the final transfer from geometric border size to ground-field border size.
--
--   **Formalization Note.** The conclusion uses the geometric border size `OAI.Computability.BorderVNP.borderSize` (circuits over the algebraic closure), and `Pstar n` is the signed path-count polynomial from the source. The hypothesis is `Nonempty (Crossing.PaidIdentity (AlgebraicClosure K) D m)`.
-- source:
--   OpenAI, An exponential bound for sunflowers (result family 379), OpenAI Math Release, November 24, 2026, Lean repository github.com/openai/math at commit 3344da5, files lean/OAI/Computability/BorderVNP/DiagonalPaidColumns.lean (theorem over_field) and lean/OAI/Computability/BorderVNP/RateCrossing.lean (definition PrimeFieldStretch).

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

theorem paidIdentityStretch (K : Type) [Field K] (q : ℕ) [CharP K q] :
    ∀ D ≥ 2, ∀ m > 0, Nonempty (PaidIdentity (AlgebraicClosure K) D m) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
        borderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)) := by
  sorry

end ProvedStretch

end BorderVNP
end Computability
end OAI
end
