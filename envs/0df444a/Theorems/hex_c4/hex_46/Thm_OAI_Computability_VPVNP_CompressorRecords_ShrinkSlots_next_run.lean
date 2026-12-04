-- Prove2me | Theorems.hex_c4.hex_46.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlots_next_run
-- name    : OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.next_run
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T20:28:22.993091+00:00
-- url     : https://prove2.me/theorems/c446e51a-9ca7-51a0-bde5-0ba751199bdc
-- title:
--   OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.next_run: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.next_run` of [lean/OAI/Computability/VPVNP/CompressorSlotState.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorSlotState.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots`, with `open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy`, `open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule`, `open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM`):
--
--   ```lean
--   theorem next_run (h : Heads) (mem : Memory w) (hdw : 2^b < 2^w) :
--       let s := levelShape (b := b) X
--       let l := selectedLayout X B sel
--       let p := X.packingData
--       let tags := bitWordFinEquiv (packingTagBits (2^a))
--       let lanes := bitWordFinEquiv g
--       let g₀ := bank s h w .genuineOwners
--       let d₀ := bank s h w .dummyOwners
--       let D := slotDirectory p s.subdivisions X.baseIndex tags lanes l (pad := pad s)
--       let hD := fun owner ↦ (slotDirectory_degree p s.subdivisions X.baseIndex tags lanes (two_le_packingColors a) l owner).trans
--         (Nat.add_sub_of_le ready.degree_budget)
--       GenuineTables p s.subdivisions X.baseIndex tags lanes l g₀ mem →
--       DummyTables X.baseIndex tags lanes (pad s) d₀ mem →
--       h.oldArc+4*(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes) ≤ h.scratch →
--       h.role+8 ≤ h.scratch → h.subdivisions+4 ≤ h.scratch → h.nextSite+sites s ≤ h.scratch → stopAddress s h < 2^w →
--       (∀ u : Word w, u.val < owners s+fields s → mem (h.scratch+fields s+u.val)=0) →
--       ∃ r : Reports w, r.Native s h mem ∧ r.Cursors s ∧
--         Tables D (2^b) (rowsHead s h) (inverseHead s h) hD (r.final mem) ∧
--         BaseForward (X.shrinkNext B ready sel) (targetsHead s h) (shiftsHead s h) (r.final mem) ∧
--         (∀ addr, addr < h.scratch ∨ stopAddress s h ≤ addr → r.final mem addr = mem addr) ∧
--         RAMBuckets.cost Report.probes r.all =
--           6*genuineCount s+3*dummyCount s+5*fields s+3*(owners s*2^b)+5*baseArcs s
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.VPVNP.BurstRAM.Memory`, `OAI.Computability.VPVNP.BurstRAM.Word`, `OAI.Computability.VPVNP.Compression.Arc`, `OAI.Computability.VPVNP.Compression.BitWord`, `OAI.Computability.VPVNP.Compression.DyadicPackingData`, `OAI.Computability.VPVNP.Compression.Site`, `OAI.Computability.VPVNP.Compression.State`, `OAI.Computability.VPVNP.Compression.bitWordFinEquiv`, `OAI.Computability.VPVNP.Compression.packingLaneBits`, `OAI.Computability.VPVNP.Compression.packingTagBits`, `OAI.Computability.VPVNP.Compression.sourcePosition`, `OAI.Computability.VPVNP.MotifBlocks.FixedBlock`, `OAI.Computability.VPVNP.MotifGrid.realWidths`, `OAI.Computability.VPVNP.Compression.PackingData.Motif`, `OAI.Computability.VPVNP.Compression.PackingData.actual`, `OAI.Computability.VPVNP.Compression.PackingData.instDecidableThick`, `OAI.Computability.VPVNP.Compression.PackingData.survivingDegree`, `OAI.Computability.VPVNP.Compression.PackingData.thick`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.Ready`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandMass`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandSource`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandTarget`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.supply`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.supplyMass`, `OAI.Computability.VPVNP.Compression.State.ShrinkSelection`, `OAI.Computability.VPVNP.Compression.State.packingData`, `OAI.Computability.VPVNP.Compression.State.two_le_packingColors` and `OAI.Computability.VPVNP.Compression.SurvivingSlots.Id` (definitions bundle `OAIQ684E001` of this split); `OAI.Computability.VPVNP.RAMBuckets.cost`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.Heads`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.Shape`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.arity`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.baseArcs`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.genuineCount`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.owners`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.sites`, `OAI.Computability.VPVNP.CompressorRecords.SlotSchedule.Directory`, `OAI.Computability.VPVNP.CompressorRecords.Slots.RecordCount`, `OAI.Computability.VPVNP.CompressorRecords.Slots.oldBaseArcCount` and `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.Phase` (definitions bundle `OAIQ684E002` of this split); `OAI.Computability.VPVNP.BurstRAM.Report`, `OAI.Computability.VPVNP.BurstRAM.Report.probes` and `OAI.Computability.VPVNP.Compression.State.shrinkNext` (definitions bundle `OAIQ684E003` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.levelShape`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.dummyCount`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.fields`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.inverseHead`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.pad`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.rowsHead`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.shiftsHead`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.stopAddress`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.targetsHead` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase` (definitions bundle `OAIQ684E004` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.selectedLayout`, `OAI.Computability.VPVNP.CompressorRecords.SlotSchedule.Tables`, `OAI.Computability.VPVNP.CompressorRecords.SlotSchedule.slotDirectory`, `OAI.Computability.VPVNP.CompressorRecords.SlotSchedule.slotDirectory_degree` and `OAI.Computability.VPVNP.CompressorRecords.Slots.ActualId` (definitions bundle `OAIQ684E006` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.BaseForward`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.Reports`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.bank`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.Reports.Cursors`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.Reports.Native`, `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.Reports.all` and `OAI.Computability.VPVNP.CompressorRecords.SlotLevel.Reports.final` (definitions bundle `OAIQ684E008` of this split); `OAI.Computability.VPVNP.CompressorRecords.SlotOwners.DummyTables` (definitions bundle `OAIQ684E012` of this split); `OAI.Computability.VPVNP.CompressorRecords.SlotOwners.GenuineTables` (definitions bundle `OAIQ684E016` of this split).
--
--   **Used by.** The proof of `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.finish_after_sweep_at` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorSlotState.lean (declaration OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.next_run)

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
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
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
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
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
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
import Mathlib.RingTheory.Localization.FractionRing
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ}
  {δ factor : ℝ}
  {k : Type*}
  [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase_p0
theorem next_run (h : Heads) (mem : Memory w) (hdw : 2^b < 2^w) :
    let s := levelShape (b := b) X
    let l := selectedLayout X B sel
    let p := X.packingData
    let tags := bitWordFinEquiv (packingTagBits (2^a))
    let lanes := bitWordFinEquiv g
    let g₀ := bank s h w .genuineOwners
    let d₀ := bank s h w .dummyOwners
    let D := slotDirectory p s.subdivisions X.baseIndex tags lanes l (pad := pad s)
    let hD := fun owner ↦ (slotDirectory_degree p s.subdivisions X.baseIndex tags lanes (two_le_packingColors a) l owner).trans
      (Nat.add_sub_of_le ready.degree_budget)
    GenuineTables p s.subdivisions X.baseIndex tags lanes l g₀ mem →
    DummyTables X.baseIndex tags lanes (pad s) d₀ mem →
    h.oldArc+4*(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes) ≤ h.scratch →
    h.role+8 ≤ h.scratch → h.subdivisions+4 ≤ h.scratch → h.nextSite+sites s ≤ h.scratch → stopAddress s h < 2^w →
    (∀ u : Word w, u.val < owners s+fields s → mem (h.scratch+fields s+u.val)=0) →
    ∃ r : Reports w, r.Native s h mem ∧ r.Cursors s ∧
      Tables D (2^b) (rowsHead s h) (inverseHead s h) hD (r.final mem) ∧
      BaseForward (X.shrinkNext B ready sel) (targetsHead s h) (shiftsHead s h) (r.final mem) ∧
      (∀ addr, addr < h.scratch ∨ stopAddress s h ≤ addr → r.final mem addr = mem addr) ∧
      RAMBuckets.cost Report.probes r.all =
        6*genuineCount s+3*dummyCount s+5*fields s+3*(owners s*2^b)+5*baseArcs s := by
  sorry

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end
