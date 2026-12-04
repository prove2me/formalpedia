-- Prove2me | Theorems.hex_9c.hex_b9.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_private_enumeration
-- name    : OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:32:40.810153+00:00
-- url     : https://prove2.me/theorems/9cb9bd66-13f7-5d81-befe-bee673de99d9
-- title:
--   OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration` of [lean/OAI/Computability/MultitapeWeakETH/PrivateEnumeration.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/PrivateEnumeration.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.MultitapeWeakETH.NativeGrid`, with `open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory Filter`, `open NodeArguments WitnessWalk DyadicBudget NetworkKernel TerminalWords TerminalGatherGeometry FactorizedCompression`, `open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement`, `open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)`, `open scoped Classical`):
--
--   ```lean
--   theorem private_enumeration :
--       ∃ run : FactorQuery → Option (List Tally), Poly run ∧
--         ∀ᶠ N : ℕ in atTop, ∀ volume : Tally, volume.length = N →
--           ∀ {n bound : ℕ} (F : RawCNF n), Valid 3 F → SAT.OccurrenceAtMost bound (ExecCNF.formulaSet F) →
--             2*n+8*(n*bound)+1 ≤ N →
--             let X := source B (gridIndex B volume)
--             let E := gridExecution B g hg volume
--             let L := (searchWidth (2*(4*stepSize B)) volume).length
--             let q : LeafSyntax.Query := (volume,tally n,SparseCountProgram.encodeBody F)
--             ∃ P : SiteParsers g X.network, contract X.network P.factors = (SAT.count (ExecCNF.formulaSet F) : A) ∧
--               ∀ (path : E.Choices) (log : CallProgram.Stores (gridWidth B volume)) (stored : Recorded B g hg volume path log),
--                 let H : ResidentHistory B g hg := ⟨volume,path,log,stored⟩
--                 let Y := E.finalState path
--                 let Q := H.finalParsers P
--                 ∀ (u : Y.network.Site) (bits : Fin (∑ i,TerminalPrefix.width Y i) → Bool),
--                   let a := half Y bits u
--                   ∃ names : (Q.witnesses u a).Choice → List (Fin hist),
--                     (∀ x l, (names x).count (order l) = (Q.witnesses u a).exponents x l) ∧
--                     (∀ x, ((Q.read u a).encode x).length ≤ L) ∧
--                     (∀ x, (∑ l, (Q.witnesses u a).exponents x l) ≤ L) ∧
--                     ∀ word ls, run (((q,((writes log,widths Y,inverse Y),List.ofFn bits)),
--                       tally ((siteOrder Y).entries.symm u).val),word) = some ls ↔
--                       ∃ x, ReaderEnumeration.decode (Q.read u a) word = some x ∧ ls = (names x).map (tally ∘ Fin.val)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Algorithms.SubexponentialSAT.ExecCNF.formulaSet`, `OAI.Algorithms.SubexponentialSAT.SAT.OccurrenceAtMost`, `OAI.Computability.IntegerMultiplication.Bits.Word`, `OAI.Computability.IntegerMultiplication.Code.Poly`, `OAI.Computability.IntegerMultiplication.Code.Tally`, `OAI.Computability.IntegerMultiplication.Code.instCodecBool`, `OAI.Computability.IntegerMultiplication.Code.instCodecList`, `OAI.Computability.IntegerMultiplication.Code.instCodecOption`, `OAI.Computability.IntegerMultiplication.Code.instCodecProd`, `OAI.Computability.IntegerMultiplication.Code.instCodecUnit`, `OAI.Computability.IntegerMultiplication.Code.tally`, `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RawCNF`, `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCountProgram.encodeBody` and `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement.Valid` (definitions bundle `OAIQ684E000` of this split); `OAI.Computability.VPVNP.Compression.BlockSchedule`, `OAI.Computability.VPVNP.Compression.State`, `OAI.Computability.VPVNP.Compression.shrinkComparison`, `OAI.Computability.VPVNP.MotifConversion.parameterData`, `OAI.Computability.VPVNP.MotifGrid.realWidths`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates`, `OAI.Computability.VPVNP.Compression.BlockSchedule.baseDegree`, `OAI.Computability.VPVNP.Compression.BlockSchedule.portComparison`, `OAI.Computability.VPVNP.Compression.BlockSchedule.portSupply`, `OAI.Computability.VPVNP.Compression.DegreeRefresh.Tie`, `OAI.Computability.VPVNP.Compression.Refresh.expanderMass`, `OAI.Computability.VPVNP.Compression.Refresh.tieMass`, `OAI.Computability.VPVNP.Compression.Refresh.tieSource`, `OAI.Computability.VPVNP.Compression.Refresh.tieTarget`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandMass`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandSource`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandTarget`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.supply`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.supplyMass`, `OAI.Computability.VPVNP.Compression.State.network`, `OAI.Computability.VPVNP.MotifBlocks.FixedBlock`, `OAI.Computability.VPVNP.MotifGrid.StrictGrids`, `OAI.Computability.VPVNP.MotifParameters.Data.Entry`, `OAI.Computability.VPVNP.MotifParameters.Data`, `OAI.Computability.VPVNP.NetworkKernel.Network`, `OAI.Computability.VPVNP.WireTensor.Tensor`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.Entry` and `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.IsSolution` (definitions bundle `OAIQ684E001` of this split); `OAI.Computability.MultitapeWeakETH.LeafSyntax.Word`, `OAI.Computability.VPVNP.CompressorRecords.ChoiceReader`, `OAI.Computability.VPVNP.NetworkKernel.MonomialWitness` and `OAI.Computability.VPVNP.PairSimulation.LocalHistory.Order` (definitions bundle `OAIQ684E002` of this split); `OAI.Computability.MultitapeWeakETH.LeafSyntax.Query`, `OAI.Computability.VPVNP.Compression.StateExecution`, `OAI.Computability.VPVNP.NetworkKernel.contract`, `OAI.Computability.VPVNP.Compression.BlockSchedule.laneBits`, `OAI.Computability.VPVNP.Compression.StateExecution.Choices`, `OAI.Computability.VPVNP.Compression.StateExecution.finalState` and `OAI.Computability.VPVNP.PairSimulation.LocalHistory.siteOrder` (definitions bundle `OAIQ684E003` of this split); `OAI.Computability.MultitapeWeakETH.DyadicBudget.searchWidth`, `OAI.Computability.MultitapeWeakETH.DyadicBudget.stepSize`, `OAI.Computability.MultitapeWeakETH.NativeGrid.Banks`, `OAI.Computability.MultitapeWeakETH.NativeGrid.CellBytes`, `OAI.Computability.MultitapeWeakETH.NativeGrid.FactorQuery`, `OAI.Computability.MultitapeWeakETH.NativeGrid.SharedData`, `OAI.Computability.MultitapeWeakETH.NativeGrid.SiteQuery`, `OAI.Computability.MultitapeWeakETH.NativeGrid.WriteBytes`, `OAI.Computability.MultitapeWeakETH.NativeGrid.source`, `OAI.Computability.MultitapeWeakETH.ReaderEnumeration.decode` and `OAI.Computability.VPVNP.PairSimulation.LocalHistory.SiteParsers` (definitions bundle `OAIQ684E006` of this split); `OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.arcCount` and `OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.width` (definitions bundle `OAIQ684E007` of this split); `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.finalParsers` (definitions bundle `OAIQ684E009` of this split); `OAI.Computability.MultitapeWeakETH.TerminalWords.inverse` and `OAI.Computability.MultitapeWeakETH.TerminalWords.widths` (definitions bundle `OAIQ684E011` of this split); `OAI.Computability.VPVNP.PairSimulation.TerminalGatherGeometry.half` (definitions bundle `OAIQ684E012` of this split); `OAI.Computability.MultitapeWeakETH.CallProgram.Stores` and `OAI.Computability.MultitapeWeakETH.NativeGrid.writes` (definitions bundle `OAIQ684E030` of this split); `OAI.Computability.MultitapeWeakETH.NativeGrid.Recorded`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridExecution`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridIndex`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridWidth`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.path` and `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.volume` (definitions bundle `OAIQ684E031` of this split); `OAI.Algorithms.SubexponentialSAT.SAT.Literal` and `OAI.Algorithms.SubexponentialSAT.SAT.count` (the published bundle `Def_SubexponentialSAT`).
--
--   **Used by.** The proof of `OAI.Computability.MultitapeWeakETH.NativeGrid.sparse_residue` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/PrivateEnumeration.lean (declaration OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration)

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
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_61.hex_fe.Def_OAIQ684E009
import Definitions.hex_12.hex_2a.Def_OAIQ684E011
import Definitions.hex_81.hex_88.Def_OAIQ684E012

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory Filter
open NodeArguments WitnessWalk DyadicBudget NetworkKernel TerminalWords TerminalGatherGeometry FactorizedCompression
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open scoped Classical
noncomputable section

variable {k A : Type} [_root_.Field k] [_root_.Field A] {S : BlockSchedule k} (B : S.Templates)
  {hist : ℕ} (order : B.Entry ≃ Fin hist) (g : B.Entry → A) (hg : B.IsSolution g)

set_option maxHeartbeats 1600000 in
theorem private_enumeration :
    ∃ run : FactorQuery → Option (List Tally), Poly run ∧
      ∀ᶠ N : ℕ in atTop, ∀ volume : Tally, volume.length = N →
        ∀ {n bound : ℕ} (F : RawCNF n), Valid 3 F → SAT.OccurrenceAtMost bound (ExecCNF.formulaSet F) →
          2*n+8*(n*bound)+1 ≤ N →
          let X := source B (gridIndex B volume)
          let E := gridExecution B g hg volume
          let L := (searchWidth (2*(4*stepSize B)) volume).length
          let q : LeafSyntax.Query := (volume,tally n,SparseCountProgram.encodeBody F)
          ∃ P : SiteParsers g X.network, contract X.network P.factors = (SAT.count (ExecCNF.formulaSet F) : A) ∧
            ∀ (path : E.Choices) (log : CallProgram.Stores (gridWidth B volume)) (stored : Recorded B g hg volume path log),
              let H : ResidentHistory B g hg := ⟨volume,path,log,stored⟩
              let Y := E.finalState path
              let Q := H.finalParsers P
              ∀ (u : Y.network.Site) (bits : Fin (∑ i,TerminalPrefix.width Y i) → Bool),
                let a := half Y bits u
                ∃ names : (Q.witnesses u a).Choice → List (Fin hist),
                  (∀ x l, (names x).count (order l) = (Q.witnesses u a).exponents x l) ∧
                  (∀ x, ((Q.read u a).encode x).length ≤ L) ∧
                  (∀ x, (∑ l, (Q.witnesses u a).exponents x l) ≤ L) ∧
                  ∀ word ls, run (((q,((writes log,widths Y,inverse Y),List.ofFn bits)),
                    tally ((siteOrder Y).entries.symm u).val),word) = some ls ↔
                    ∃ x, ReaderEnumeration.decode (Q.read u a) word = some x ∧ ls = (names x).map (tally ∘ Fin.val) := by
  sorry

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end
