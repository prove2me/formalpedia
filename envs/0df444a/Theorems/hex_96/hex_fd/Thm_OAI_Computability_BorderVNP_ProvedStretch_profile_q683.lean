-- Prove2me | Theorems.hex_96.hex_fd.Thm_OAI_Computability_BorderVNP_ProvedStretch_profile_q683
-- name    : OAI.Computability.BorderVNP.ProvedStretch.profile_q683
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-02T21:08:23.304429+00:00
-- url     : https://prove2.me/theorems/96fd43dc-0ee9-5e18-8b0b-ad6e3969a1a3
-- title:
--   OAI.Computability.BorderVNP.ProvedStretch.profile_q683: border size of the signed path-count polynomial from a profile shortening
-- statement:
--   A cited external result in the split of OpenAI's proof of `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane`: the border-circuit lower bound that the proof takes from OpenAI's companion development on border complexity. Its proof lies outside this split, in OpenAI's Lean files under OAI/Computability/BorderVNP and what they import. The statement is OpenAI's (OpenAI Math Release, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0), the declaration `OAI.Computability.BorderVNP.ProvedStretch.profile` at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.BorderVNP.ProvedStretch`, with `open Crossing Filter VPVNP MvPolynomial`):
--
--   ```lean
--   theorem profile_q683 (K : Type) [Field K] (q : ℕ) [CharP K q]
--       (shortening : HasProfileShortening (AlgebraicClosure K)) :
--       ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
--         groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)) := by
--     sorry
--   ```
--
--   In words: let $K$ be a field of characteristic $q$ (possibly $0$) whose algebraic closure $\bar K$ has a profile shortening. Then there is $\varepsilon>0$ such that for all sufficiently large $n$,
--
--   $$2^{\,n^{\varepsilon}}\ \le\ \operatorname{bsize}_{\bar K}\bigl(P^*_n\bigr),$$
--
--   where $P^*_n$ is the signed path-count polynomial over the integers, mapped to $\bar K$.
--
--   **Definitions** (definitions bundle `OAIQ683EF000` of this split).
--   - `OAI.Computability.BorderVNP.Crossing.HasProfileShortening`: for some number of directions $D\ge2$ and width $m>0$, the antipodal equality tensor has a finite identity as a sum of placed networks whose repeated copies can be realized, histogram by histogram, at a uniformly smaller wire cost.
--   - `OAI.Computability.BorderVNP.groundBorderSize`: the least number of gates $s$ such that the degree-$d$ coefficient vector of the polynomial lies in the Zariski closure of the degree-$d$ coefficient vectors of circuits with at most $s$ gates and constants in the same field.
--   - `OAI.Computability.BorderVNP.Pstar`: the polynomial in paired bit variables whose coefficient at the word $x\in\{0,1\}^n$ is the signed number of halting paths on input $x$ within $n^{100}$ simulated steps.
-- source:
--   OpenAI, Finite Fourier transform complexity (result family 379), OpenAI Math Release, November 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalPaidColumns.lean (declaration OAI.Computability.BorderVNP.ProvedStretch.profile)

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
import Definitions.hex_34.hex_92.Def_OAIQ683EF000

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

theorem profile_q683 (K : Type) [Field K] (q : ℕ) [CharP K q]
    (shortening : HasProfileShortening (AlgebraicClosure K)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
      groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)) := by
  sorry

end ProvedStretch

end BorderVNP
end Computability
end OAI
end
