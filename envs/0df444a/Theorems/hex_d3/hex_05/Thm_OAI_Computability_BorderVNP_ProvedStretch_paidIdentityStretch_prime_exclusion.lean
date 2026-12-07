-- Prove2me | Theorems.hex_d3.hex_05.Thm_OAI_Computability_BorderVNP_ProvedStretch_paidIdentityStretch_prime_exclusion
-- name    : OAI.Computability.BorderVNP.ProvedStretch.paidIdentityStretch_prime_exclusion
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-06T23:13:11.318224+00:00
-- url     : https://prove2.me/theorems/d3056be1-196e-51ff-8f15-f1f8bde186f8
-- title:
--   Exclusion form of the border stretch from a profile shortening at the algebraic closure of a prime field
-- statement:
--   **The exclusion form of Theorem 3.1 (stretch) at $\overline{\mathbb{F}}_p$.**
--
--   Let $p$ be a prime, $D\ge 2$ and $m>0$. Suppose that the antipodal tensor of format $D$ and length $m$ over $\overline{\mathbb{F}}_p$ admits a *profile shortening*: a finite exact identity by placed bit-cable networks with a uniform positive saving fraction $\nu$ and, for every multiplicity $j>0$ and every ordered histogram of $j$ terms, a placed realization of the corresponding profile with cost at most $(1-\nu)\,2Dmj$.
--
--   Then there is a real $\sigma>0$ such that for every sufficiently large $n$, no circuit with at most
--   $$\left\lfloor 2^{\,n^{\sigma}}\right\rfloor$$
--   gates approximates the degree-$n$ coefficient vector of the signed path-count polynomial $P^*_n$ in the geometric Zariski closure over $\overline{\mathbb{F}}_p$.
--
--   This is the remaining open core of Theorem 3.2 at the prime field, stated in the form in which the paper's Lemmas 3.2 and 3.3 prove it. It is the hypothesis consumed by the source's `stretch_bound_of_exclusion`, which converts the exclusion into the border-size inequality
--   $$2^{\,n^{\sigma}}\le \operatorname{borderSize}_n(P^*_n),$$
--   and it is the conclusion supplied by the native-column construction of the source (`paid_native_columns` followed by `stretch_of_native_columns`). The formulation deliberately avoids the minimum `borderSize`: a proof only has to rule out the approximation predicate `BorderApprox` at the single floor $\lfloor 2^{n^{\sigma}}\rfloor$, for one fixed exponent and all large lengths.
--
--   **Formalization Note.** The hypotheses are the bundle definitions `Crossing.HasProfileShortening`, `Crossing.ProfileShortening`, `BorderApprox`, and `Pstar`; the floor is `Nat.floor` of the real power. The statement is the positive-characteristic prime-field instance of the paper's Theorem 3.1, at the algebraic closure of $\mathbb{F}_p$ rather than for an arbitrary field of characteristic $p$.
-- source:
--   OpenAI, An exponential bound for sunflowers (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math at commit 3344da5, lean/OAI/Computability/BorderVNP/DiagonalPaidColumns.lean (theorems over_field and prime, the latter from over_field (ZMod p) p), lean/OAI/Computability/BorderVNP/DiagonalStretchAssembly.lean (theorem stretch_of_native_columns and structure NativeColumns), and lean/OAI/Computability/BorderVNP/DiagonalUniformResources.lean (theorem stretch_bound_of_exclusion); the exclusion form is Theorem 3.1 (stretch) of preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf. Apache License 2.0.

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

theorem paidIdentityStretch_prime_exclusion (p : ℕ) [Fact p.Prime]
    (h : HasProfileShortening (AlgebraicClosure (ZMod p))) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ BorderApprox n ⌊(2 : ℝ)^((n : ℝ)^σ)⌋₊
        (map (Int.castRingHom (AlgebraicClosure (ZMod p))) (Pstar n)) := by
  sorry

end ProvedStretch

end BorderVNP
end Computability
end OAI
end
