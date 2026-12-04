-- Prove2me | Theorems.hex_92.hex_49.Thm_OAI_Computability_VPVNP_CompressorRecords_ScheduledTrace_PassRun_ofPacketGroups
-- name    : OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T20:02:50.660389+00:00
-- url     : https://prove2.me/theorems/92493f7c-8f6b-5a68-9c40-f16c5a093911
-- title:
--   OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups` of [lean/OAI/Computability/VPVNP/CompressorPacketPassRun.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorPacketPassRun.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace`, with `open BurstRAM Compression BlockPlanner DescriptorSpace Schedule SourceTransport PassTimeline PairSimulation.LocalHistory`, `open scoped Fin.CommRing`):
--
--   ```lean
--   theorem PassRun.ofPacketGroups (pre : List (SourceOnline.Packet (A) w)) (term : p.step.Choice → SourceOnline.Packet (A) w)
--       (tail : p.step.Choice → List (SourceOnline.Packet (A) w))
--       (first : SourceOnline.Group (A) L (pub 2) small (loc.first B) total raw pre)
--       (middle : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length) total
--         (SourceOnline.post raw pre) [term i])
--       (last : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length+1) total (term i).output (tail i))
--       (emptyPre : ∀ e ∈ pre, e.stage.choices = List.replicate e.stage.choices.length [])
--       (emptyTail : ∀ i, ∀ e ∈ tail i, e.stage.choices = List.replicate e.stage.choices.length [])
--       (termBits : ∀ i, (term i).stage.choices = List.ofFn (workerTapes o w i))
--       (clock : small ≤ cap) (big : Online.Run.ControlBounds (A).plan cap (w := w))
--       (bounds : Online.Run.ControlBounds (A).plan small (w := w))
--       (arityEq : arity (A).catalog = L.shape.arity) (baseEq : (pub 2).val = L.base) (fit : levelStart L 0 < 2^w)
--       (preFits : loc.first B+pre.length < total) (endFits : loc.finish B ≤ total)
--       (lengths : ∀ i, loc.first B+pre.length+1+(tail i).length = loc.finish B)
--       (room : total ≤ directoryRows L) (agree : Agree (levelStart L 0 ≤ ·) raw m)
--       (ready : Boundary resident pub (levelWords L : Word w) total (loc.first B) past X m)
--       (worker : WorkerInput o w) (operands : SelectorSite.SourceWorker worker L (term (defaultSelection o)))
--       (stored : ∀ i, resident (past++[level o encode i]) (p.next i) (SourceOnline.post (term i).output (tail i)))
--       (transfer : ∀ i u v, Agree (levelStart L 0 ≤ ·) u v →
--         resident (past++[level o encode i]) (p.next i) u → resident (past++[level o encode i]) (p.next i) v)
--       (charges : ∀ i, groupCost (A) pre + groupCost (A) [term i] + groupCost (A) (tail i) ≤ rate) :
--       Nonempty (PassRun resident pub (levelWords L : Word w) total cap small rate loc o encode past m)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.VPVNP.BurstRAM.Memory`, `OAI.Computability.VPVNP.BurstRAM.Word`, `OAI.Computability.VPVNP.Compression.BlockSchedule`, `OAI.Computability.VPVNP.Compression.State`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates`, `OAI.Computability.VPVNP.Compression.State.network`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Visit`, `OAI.Computability.VPVNP.NetworkKernel.Step`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.Entry`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.IsSolution` and `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.Shape` (definitions bundle `OAIQ684E001` of this split); `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.Located` (definitions bundle `OAIQ684E002` of this split); `OAI.Computability.VPVNP.Compression.StatePass`, `OAI.Computability.VPVNP.CompressorRecords.PassOrigin`, `OAI.Computability.VPVNP.CompressorRecords.SelectedLevel`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.Layout`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.directoryRows`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.levelStart`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.levelWords`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.catalog` and `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.size` (definitions bundle `OAIQ684E003` of this split); `OAI.Computability.VPVNP.CompressorRecords.SourceTransport.Agree` (definitions bundle `OAIQ684E004` of this split); `OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput`, `OAI.Computability.VPVNP.PairSimulation.LocalHistory.workerTapes` and `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.Run.ControlBounds` (definitions bundle `OAIQ684E005` of this split); `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Packet`, `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Visit`, `OAI.Computability.VPVNP.CompressorRecords.SourceWalk.Packet.output` and `OAI.Computability.VPVNP.CompressorRecords.SourceWalk.Packet` (definitions bundle `OAIQ684E007` of this split); `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Group` and `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.post` (definitions bundle `OAIQ684E011` of this split); `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun` (definitions bundle `OAIQ684E021` of this split); `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.script`, `OAI.Computability.VPVNP.CompressorRecords.PassOrigin.motifCount`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.arity` and `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.plan` (definitions bundle `OAIQ684E029` of this split); `OAI.Computability.VPVNP.PairSimulation.LocalHistory.defaultSelection` (definitions bundle `OAIQ684E030` of this split); `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.Resident` (definitions bundle `OAIQ684E031` of this split); `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.Boundary`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.groupCost`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.level` and `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.SelectorSite.SourceWorker` (definitions bundle `OAIQ684E035` of this split); `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.Located.finish` and `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.Located.first` (definitions bundle `OAIQ684E036` of this split).
--
--   **Used by.** The proof of `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledRun.ofSources` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorPacketPassRun.lean (declaration OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups)

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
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
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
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
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Definitions.hex_bd.hex_93.Def_OAIQ684E021

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM Compression BlockPlanner DescriptorSpace Schedule SourceTransport PassTimeline PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {R : Type*} [CommRing R]
  {f : B.Entry → R} {hf : B.IsSolution f} {w small cap total rate : ℕ} {pub : Fin 11 → Word w}
  {L : Layout} {resident : Resident B f hf w} {loc : Located S.steps}
  {a g b n : ℕ} {X : State a g} {p : StatePass R X b n} {o : PassOrigin B f hf p}
  {encode : p.step.Choice → List Bool} {past : List (SelectedLevel B f hf)} {raw m : Memory w}
local notation "A" => BlockProgram.script B
set_option quotPrecheck false in
local notation "pt" => Workspace.ports (arity (BlockProgram.script B).catalog) (pub 2)
set_option quotPrecheck false in
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex (BlockProgram.script B).size (BlockProgram.script B).size)

theorem PassRun.ofPacketGroups (pre : List (SourceOnline.Packet (A) w)) (term : p.step.Choice → SourceOnline.Packet (A) w)
    (tail : p.step.Choice → List (SourceOnline.Packet (A) w))
    (first : SourceOnline.Group (A) L (pub 2) small (loc.first B) total raw pre)
    (middle : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length) total
      (SourceOnline.post raw pre) [term i])
    (last : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length+1) total (term i).output (tail i))
    (emptyPre : ∀ e ∈ pre, e.stage.choices = List.replicate e.stage.choices.length [])
    (emptyTail : ∀ i, ∀ e ∈ tail i, e.stage.choices = List.replicate e.stage.choices.length [])
    (termBits : ∀ i, (term i).stage.choices = List.ofFn (workerTapes o w i))
    (clock : small ≤ cap) (big : Online.Run.ControlBounds (A).plan cap (w := w))
    (bounds : Online.Run.ControlBounds (A).plan small (w := w))
    (arityEq : arity (A).catalog = L.shape.arity) (baseEq : (pub 2).val = L.base) (fit : levelStart L 0 < 2^w)
    (preFits : loc.first B+pre.length < total) (endFits : loc.finish B ≤ total)
    (lengths : ∀ i, loc.first B+pre.length+1+(tail i).length = loc.finish B)
    (room : total ≤ directoryRows L) (agree : Agree (levelStart L 0 ≤ ·) raw m)
    (ready : Boundary resident pub (levelWords L : Word w) total (loc.first B) past X m)
    (worker : WorkerInput o w) (operands : SelectorSite.SourceWorker worker L (term (defaultSelection o)))
    (stored : ∀ i, resident (past++[level o encode i]) (p.next i) (SourceOnline.post (term i).output (tail i)))
    (transfer : ∀ i u v, Agree (levelStart L 0 ≤ ·) u v →
      resident (past++[level o encode i]) (p.next i) u → resident (past++[level o encode i]) (p.next i) v)
    (charges : ∀ i, groupCost (A) pre + groupCost (A) [term i] + groupCost (A) (tail i) ≤ rate) :
    Nonempty (PassRun resident pub (levelWords L : Word w) total cap small rate loc o encode past m) := by
  sorry

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end
