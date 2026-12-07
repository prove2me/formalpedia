-- Prove2me | Theorems.hex_ab.hex_e2.Thm_OAI_Computability_BorderVNP_ProvedStretch_paidIdentityStretch_rat
-- name    : OAI.Computability.BorderVNP.ProvedStretch.paidIdentityStretch_rat
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-06T18:44:29.664935+00:00
-- url     : https://prove2.me/theorems/abe29822-9444-5fbf-a976-e9b313ebc930
-- title:
--   Border-size stretch from a paid antipodal identity at the algebraic closure of the rationals
-- statement:
--   **The paid-identity form of Theorem 3.2 over $\overline{\mathbb{Q}}$.**
--
--   Let $D\ge 2$ and $m>0$. Suppose that the antipodal tensor of format $D$ and length $m$ over the algebraic closure $\overline{\mathbb{Q}}$ admits a *paid identity*: a finite exact identity by placed bit-cable networks with a uniform wire-length cap $c$ and a strict selector-cost saving,
--   $$c+2D\lceil\log_2 \operatorname{count}\rceil<2Dm.$$
--   Then there is $\varepsilon>0$ such that for every sufficiently large $n$,
--   $$2^{n^\varepsilon}\le \operatorname{borderSize}_n(P^*_n),$$
--   where $\operatorname{borderSize}_n$ is the degree-$n$ geometric border circuit size and $P^*_n$ is the signed path-count polynomial, both over $\overline{\mathbb{Q}}$.
--
--   This is the fixed-field core of the field-uniform characteristic-zero theorem. It is exactly the rational instance of the source's `ProvedStretch.rational` (the theorem `over_field ℚ 0` of `DiagonalPaidColumns.lean`), stated for the algebraic closure of the rationals rather than for an arbitrary characteristic-zero field. The field-uniform target is recovered from this statement by the algebraic descent of paid identities to $\overline{\mathbb{Q}}$ and the invariance of the border size of an integral polynomial under field extension.
-- source:
--   OpenAI, An exponential bound for sunflowers (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math at commit 3344da5, lean/OAI/Computability/BorderVNP/DiagonalPaidColumns.lean (theorem rational, obtained from over_field ℚ 0) and DiagonalStretchAssembly.lean (theorem stretch_of_native_columns); Apache License 2.0.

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

theorem paidIdentityStretch_rat :
    ∀ D ≥ 2, ∀ m > 0, Nonempty (PaidIdentity (AlgebraicClosure ℚ) D m) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
        borderSize n (map (Int.castRingHom (AlgebraicClosure ℚ)) (Pstar n)) := by
  sorry

end ProvedStretch

end BorderVNP
end Computability
end OAI
end
