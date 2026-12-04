-- Prove2me | Theorems.hex_76.hex_99.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_guarded_visitor
-- name    : OAI.Computability.MultitapeWeakETH.NativeGrid.guarded_visitor
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:31:26.761184+00:00
-- url     : https://prove2.me/theorems/7699f77d-9e89-5104-8b62-a5966c5166d9
-- title:
--   OAI.Computability.MultitapeWeakETH.NativeGrid.guarded_visitor: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.MultitapeWeakETH.NativeGrid.guarded_visitor` of [lean/OAI/Computability/MultitapeWeakETH/GuardedHistory.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/GuardedHistory.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.MultitapeWeakETH.NativeGrid`, with `open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation NetworkKernel`, `open LocalHistory NodeArguments TraversalRows WitnessWalk DyadicBudget`, `open scoped Classical`):
--
--   ```lean
--   theorem guarded_visitor :
--       ∃ visit : Visit VisitContext, Poly visit ∧ ∃ N : ℕ,
--         (∀ ctx, Descent visit ctx (fun j => size j ≤ (visitRoom B ctx).length)
--           (fun j => (B.recordLimit+1)^j.1.1.length)) ∧
--         ∀ (H : ResidentHistory B f hf) (q : LeafSyntax.Query), q.1 = H.volume → 1 < H.volume.length →
--           N ≤ gridIndex B H.volume →
--           let X := source B (gridIndex B H.volume)
--           ∀ P : SiteParsers f X.network,
--           (∀ u h c l, (P.witnesses u h).exponents c l = 0) →
--           (∀ u h bits, ((P.read u h).read bits).map Prod.snd =
--             CNFNetwork.SwitchFactor.sourceRead (stepSize B) ((q,tally ((siteOrder X).entries.symm u).val,packed X u h),bits)) →
--           SiteSpec order visit (q,writes H.log) (H.finalParsers P)
--             (inputJob ((gridExecution B f hf H.volume).finalState H.path) H.passes.length)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.IntegerMultiplication.Bits.Word`, `OAI.Computability.IntegerMultiplication.Code.Poly`, `OAI.Computability.IntegerMultiplication.Code.Tally`, `OAI.Computability.IntegerMultiplication.Code.instCodecBool`, `OAI.Computability.IntegerMultiplication.Code.instCodecList`, `OAI.Computability.IntegerMultiplication.Code.instCodecOption`, `OAI.Computability.IntegerMultiplication.Code.instCodecProd`, `OAI.Computability.IntegerMultiplication.Code.instCodecUnit`, `OAI.Computability.IntegerMultiplication.Code.size` and `OAI.Computability.IntegerMultiplication.Code.tally` (definitions bundle `OAIQ684E000` of this split); `OAI.Computability.VPVNP.Compression.BlockSchedule`, `OAI.Computability.VPVNP.Compression.State`, `OAI.Computability.VPVNP.Compression.shrinkComparison`, `OAI.Computability.VPVNP.MotifConversion.parameterData`, `OAI.Computability.VPVNP.MotifGrid.realWidths`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates`, `OAI.Computability.VPVNP.Compression.BlockSchedule.baseDegree`, `OAI.Computability.VPVNP.Compression.BlockSchedule.portComparison`, `OAI.Computability.VPVNP.Compression.BlockSchedule.portSupply`, `OAI.Computability.VPVNP.Compression.DegreeRefresh.Tie`, `OAI.Computability.VPVNP.Compression.Refresh.expanderMass`, `OAI.Computability.VPVNP.Compression.Refresh.tieMass`, `OAI.Computability.VPVNP.Compression.Refresh.tieSource`, `OAI.Computability.VPVNP.Compression.Refresh.tieTarget`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandMass`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandSource`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandTarget`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.supply`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.supplyMass`, `OAI.Computability.VPVNP.Compression.State.network`, `OAI.Computability.VPVNP.MotifBlocks.FixedBlock`, `OAI.Computability.VPVNP.MotifGrid.StrictGrids`, `OAI.Computability.VPVNP.MotifParameters.Data.Entry`, `OAI.Computability.VPVNP.MotifParameters.Data`, `OAI.Computability.VPVNP.NetworkKernel.Network.Half`, `OAI.Computability.VPVNP.NetworkKernel.Network`, `OAI.Computability.VPVNP.WireTensor.Tensor`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.Entry` and `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.IsSolution` (definitions bundle `OAIQ684E001` of this split); `OAI.Computability.MultitapeWeakETH.LeafSyntax.Word`, `OAI.Computability.VPVNP.CompressorRecords.ChoiceReader`, `OAI.Computability.VPVNP.NetworkKernel.MonomialWitness` and `OAI.Computability.VPVNP.PairSimulation.LocalHistory.Order` (definitions bundle `OAIQ684E002` of this split); `OAI.Computability.MultitapeWeakETH.LeafSyntax.Query`, `OAI.Computability.VPVNP.CompressorRecords.SelectedLevel`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor.SourceQuery`, `OAI.Computability.VPVNP.Compression.BlockSchedule.laneBits`, `OAI.Computability.VPVNP.Compression.StateExecution.finalState`, `OAI.Computability.VPVNP.PairSimulation.LocalHistory.siteOrder` and `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.recordLimit` (definitions bundle `OAIQ684E003` of this split); `OAI.Computability.MultitapeWeakETH.DyadicBudget.stepSize`, `OAI.Computability.MultitapeWeakETH.NativeGrid.CellBytes`, `OAI.Computability.MultitapeWeakETH.NativeGrid.VisitContext`, `OAI.Computability.MultitapeWeakETH.NativeGrid.WriteBytes`, `OAI.Computability.MultitapeWeakETH.NativeGrid.source`, `OAI.Computability.MultitapeWeakETH.WitnessWalk.Answer`, `OAI.Computability.MultitapeWeakETH.WitnessWalk.Job`, `OAI.Computability.MultitapeWeakETH.WitnessWalk.Visit`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor.sourceRead`, `OAI.Computability.VPVNP.PairSimulation.LocalHistory.SiteParsers` and `OAI.Computability.VPVNP.PairSimulation.NodeArguments.packed` (definitions bundle `OAIQ684E006` of this split); `OAI.Computability.MultitapeWeakETH.NativeGrid.visitRoom` and `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.finalParsers` (definitions bundle `OAIQ684E009` of this split); `OAI.Computability.MultitapeWeakETH.WitnessWalk.Descent` and `OAI.Computability.MultitapeWeakETH.WitnessWalk.SiteSpec` (definitions bundle `OAIQ684E011` of this split); `OAI.Computability.MultitapeWeakETH.NativeGrid.writes` (definitions bundle `OAIQ684E030` of this split); `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridExecution`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridIndex`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridWidth`, `OAI.Computability.MultitapeWeakETH.NativeGrid.inputJob`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.log`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.passes`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.path` and `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.volume` (definitions bundle `OAIQ684E031` of this split).
--
--   **Used by.** The proof of `OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/GuardedHistory.lean (declaration OAI.Computability.MultitapeWeakETH.NativeGrid.guarded_visitor)

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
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
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_61.hex_fe.Def_OAIQ684E009
import Definitions.hex_12.hex_2a.Def_OAIQ684E011

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation NetworkKernel
open LocalHistory NodeArguments TraversalRows WitnessWalk DyadicBudget
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}

theorem guarded_visitor :
    ∃ visit : Visit VisitContext, Poly visit ∧ ∃ N : ℕ,
      (∀ ctx, Descent visit ctx (fun j => size j ≤ (visitRoom B ctx).length)
        (fun j => (B.recordLimit+1)^j.1.1.length)) ∧
      ∀ (H : ResidentHistory B f hf) (q : LeafSyntax.Query), q.1 = H.volume → 1 < H.volume.length →
        N ≤ gridIndex B H.volume →
        let X := source B (gridIndex B H.volume)
        ∀ P : SiteParsers f X.network,
        (∀ u h c l, (P.witnesses u h).exponents c l = 0) →
        (∀ u h bits, ((P.read u h).read bits).map Prod.snd =
          CNFNetwork.SwitchFactor.sourceRead (stepSize B) ((q,tally ((siteOrder X).entries.symm u).val,packed X u h),bits)) →
        SiteSpec order visit (q,writes H.log) (H.finalParsers P)
          (inputJob ((gridExecution B f hf H.volume).finalState H.path) H.passes.length) := by
  sorry

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end
