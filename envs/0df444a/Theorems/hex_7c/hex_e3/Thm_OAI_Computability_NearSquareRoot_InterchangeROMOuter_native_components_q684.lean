-- Prove2me | Theorems.hex_7c.hex_e3.Thm_OAI_Computability_NearSquareRoot_InterchangeROMOuter_native_components_q684
-- name    : OAI.Computability.NearSquareRoot.InterchangeROMOuter.native_components_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:59.823533+00:00
-- url     : https://prove2.me/theorems/7ce3777f-6935-59f9-a58b-8f99b03d82b8
-- title:
--   OAI.Computability.NearSquareRoot.InterchangeROMOuter.native_components_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.InterchangeROMOuter.native_components` of [lean/OAI/Computability/NearSquareRoot/InterchangeROMOuterComponents.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/InterchangeROMOuterComponents.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.InterchangeROMOuter`, with `open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Interchange`):
--
--   ```lean
--   theorem native_components_q684 (F : InterchangeROMFront.Core) :
--       ∃ kb kc ku : ℕ, ComponentRuns F templateEnter templateLeave kb kc ku
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.InterchangeROMFront.Core`, `OAI.Computability.NearSquareRoot.InterchangeROMOuter.templateEnter` and `OAI.Computability.NearSquareRoot.InterchangeROMOuter.templateLeave` (definitions bundle `OAIQ684N021` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMFamily.ComponentRuns` (definitions bundle `OAIQ684N024` of this split).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.InterchangeROMFamily.exists_native_family_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/InterchangeROMOuterComponents.lean (declaration OAI.Computability.NearSquareRoot.InterchangeROMOuter.native_components)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Interchange
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMFamily

theorem native_components_q684 (F : InterchangeROMFront.Core) :
    ∃ kb kc ku : ℕ, ComponentRuns F templateEnter templateLeave kb kc ku := by
  sorry

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end
