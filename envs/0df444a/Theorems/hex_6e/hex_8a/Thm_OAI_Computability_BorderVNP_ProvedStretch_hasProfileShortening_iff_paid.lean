-- Prove2me | Theorems.hex_6e.hex_8a.Thm_OAI_Computability_BorderVNP_ProvedStretch_hasProfileShortening_iff_paid
-- name    : OAI.Computability.BorderVNP.ProvedStretch.hasProfileShortening_iff_paid
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-05T19:37:57.860945+00:00
-- url     : https://prove2.me/theorems/6e8a5319-1912-5489-b9a1-54f7fef9437f
-- title:
--   Profile shortenings and paid antipodal identities are equivalent (border VNP normalization)
-- statement:
--   Let $K$ be a field. In the border-VNP development, a **profile shortening** for the antipodal tensor is a finite exact identity together with uniformly shorter realizations of every ordered histogram contraction (Definition 3.1). A **paid identity** is a finite exact identity for the antipodal tensor whose individual terms have a uniform wire-length cap and whose cap plus the rounded binary selector cost is strictly smaller than the direct terminal wire length.
--
--   The theorem asserts that the two existence conditions are equivalent:
--   $$
--   \operatorname{HasProfileShortening}(K)
--   \iff
--   \exists D\ge 2,\ \exists m>0,\ \operatorname{Nonempty}(\operatorname{PaidIdentity}(K,D,m)).
--   $$
--   The forward direction normalizes a profile shortening: the finitely many histogram profiles are paid for by one sufficiently large power, and the canonical histogram wiring realizes the required shorter networks. The reverse direction uses the canonical profile construction attached to a paid identity. This is the normalization step that lets Theorem 3.2 be stated either for profile shortenings or for paid identities.
--
--   **Formalization Note.** `HasProfileShortening` and `PaidIdentity` are the structures `OAI.Computability.BorderVNP.Crossing.HasProfileShortening` and `OAI.Computability.BorderVNP.Crossing.PaidIdentity` from the published definition bundle `Def_OAIQ682EF000`.
-- source:
--   OpenAI, An exponential bound for sunflowers (result family 379), OpenAI Math Release, November 24, 2026, Lean repository github.com/openai/math at commit 3344da5, file lean/OAI/Computability/BorderVNP/CrossingNormalization.lean, theorem hasProfileShortening_iff_paid.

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

theorem hasProfileShortening_iff_paid (K : Type) [Field K] :
    HasProfileShortening K ↔ ∃ D ≥ 2, ∃ m > 0, Nonempty (PaidIdentity K D m) := by
  sorry

end ProvedStretch

end BorderVNP
end Computability
end OAI
end
