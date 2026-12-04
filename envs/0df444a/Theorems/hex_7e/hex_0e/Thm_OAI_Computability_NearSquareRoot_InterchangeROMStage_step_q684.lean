-- Prove2me | Theorems.hex_7e.hex_0e.Thm_OAI_Computability_NearSquareRoot_InterchangeROMStage_step_q684
-- name    : OAI.Computability.NearSquareRoot.InterchangeROMStage.step_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:41.27023+00:00
-- url     : https://prove2.me/theorems/7e0ed689-fdb3-57da-819d-7df32b81882a
-- title:
--   OAI.Computability.NearSquareRoot.InterchangeROMStage.step_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.InterchangeROMStage.step` of [lean/OAI/Computability/NearSquareRoot/InterchangeROMStageStep.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/InterchangeROMStageStep.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.InterchangeROMStage`, with `open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom`):
--
--   ```lean
--   theorem step_q684 (job : Job Q) (charts : List Opcode.Word) (wordCmd : Opcode.Word → Cmd) (header : Tree)
--       (requests : (k : Fin 6) → r.Field c.2.2.1 k → List Q) (W S D : ℕ)
--       (active : ∀ k : Fin 5, 0 < (c.1.bank (inputBoundary k)).length*c.2.2.1)
--       (movement : ∀ k z d, Step job (wordCmd (lookup charts (r.operand (r.moveAt k z)))) header
--         (runRow c r addr payload π data (routePos k) (r.srcAt k z) d)
--         (runRow c r addr payload π data (routePos k+1) z d) (requests k (z,d)) W S D) :
--       let m := mass header addr.count payload.count
--       Step job (rawStage c.1 c.2.1 c.2.2.1 (gateMatrix c) charts wordCmd) header
--         (r.Tape 0 c.2.2.1 (runRow c r addr payload π data 0))
--         (runState c r addr payload π data header 11)
--         (r.ledger c.2.2.1 requests) (stageFactor c*m+fieldCount c.1 c.2.2.1*W)
--         (localFactor c*m+S) (localFactor c*m+D+1)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.IntegerMultiplication.Strip.Series` and `OAI.Computability.IntegerMultiplication.Strip.Series.count` (definitions bundle `OAIQ684N000` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Role`, `OAI.Computability.NearSquareRoot.Opcode.Word`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.bank` and `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.labels` (definitions bundle `OAIQ684N003` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMStageTable.inputBoundary` and `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.routePos` (definitions bundle `OAIQ684N004` of this split); `OAI.Computability.IntegerMultiplication.Loom.Job` (definitions bundle `OAIQ684N005` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMStageTable.Parameters`, `OAI.Computability.NearSquareRoot.InterchangeROMStageTable.gateMatrix`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization` and `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.Boundary` (definitions bundle `OAIQ684N010` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMSequence.Step`, `OAI.Computability.NearSquareRoot.InterchangeROMStageVolume.localFactor`, `OAI.Computability.NearSquareRoot.InterchangeROMStageVolume.mass`, `OAI.Computability.NearSquareRoot.InterchangeROMStageVolume.stageFactor` and `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.Tape` (definitions bundle `OAIQ684N016` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMStage.fieldCount`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.lookup`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.rawStage`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.runRow`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.runState`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.Field`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.NativeMove`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.ledger`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.moveAt`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.operand` and `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.srcAt` (definitions bundle `OAIQ684N024` of this split); `OAI.Computability.IntegerMultiplication.Code.Cmd` and `OAI.Computability.IntegerMultiplication.Code.Tree` (the published bundle `Def_OAIQ684E000`).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.routed_open_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/InterchangeROMStageStep.lean (declaration OAI.Computability.NearSquareRoot.InterchangeROMStage.step)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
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
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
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
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
import Mathlib.Logic.Equiv.Defs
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  Space InterchangeSpace Frame.Realization InterchangeROMStageVolume InterchangeROMStageTable
  InterchangeROMSequence

variable {Q A Y : Type} (c : Parameters) (r : Frame.Realization c.1) [Fact c.2.1.Prime]
  (addr : Series A) (payload : Series Y) (π : r.NativeMove → Equiv.Perm (A × Y))
  (data : Fin (Frame.labels c.1) → A × Y → Fin c.2.2.1 → ZMod c.2.1)

theorem step_q684 (job : Job Q) (charts : List Opcode.Word) (wordCmd : Opcode.Word → Cmd) (header : Tree)
    (requests : (k : Fin 6) → r.Field c.2.2.1 k → List Q) (W S D : ℕ)
    (active : ∀ k : Fin 5, 0 < (c.1.bank (inputBoundary k)).length*c.2.2.1)
    (movement : ∀ k z d, Step job (wordCmd (lookup charts (r.operand (r.moveAt k z)))) header
      (runRow c r addr payload π data (routePos k) (r.srcAt k z) d)
      (runRow c r addr payload π data (routePos k+1) z d) (requests k (z,d)) W S D) :
    let m := mass header addr.count payload.count
    Step job (rawStage c.1 c.2.1 c.2.2.1 (gateMatrix c) charts wordCmd) header
      (r.Tape 0 c.2.2.1 (runRow c r addr payload π data 0))
      (runState c r addr payload π data header 11)
      (r.ledger c.2.2.1 requests) (stageFactor c*m+fieldCount c.1 c.2.2.1*W)
      (localFactor c*m+S) (localFactor c*m+D+1) := by
  sorry

end InterchangeROMStage

end

end NearSquareRoot
end Computability
end OAI
end
