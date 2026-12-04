-- Prove2me | Theorems.hex_d9.hex_ae.Thm_OAI_Computability_NearSquareRoot_GeneratorInputRun_Programs_uniformMultiplicationSpec_q684
-- name    : OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T04:33:05.190272+00:00
-- url     : https://prove2.me/theorems/d9aede03-7d5d-54e9-81a6-e1e865eecf28
-- title:
--   OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec_q684 (OpenAI intermediate lemma)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec` of [lean/OAI/Computability/NearSquareRoot/ScheduleGeneratorRace.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleGeneratorRace.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.GeneratorInputRun`, with `open IntegerMultiplication TM Universal ScheduleMachine Filter Uniform.IndexedSlot`, `open scoped Classical`):
--
--   ```lean
--   theorem Programs.uniformMultiplicationSpec_q684 [Finite A] [Fintype I] [DecidableEq I] [DecidableEq A]
--       (f : Programs A I) (p : Ports A I) (enum : Tag A I ≃ Fin (M+1))
--       (eff : Computable (fun i => GeneratorPipeline.symbolWord enum (f.code i)))
--       {D K b : ℕ} (runs : f.Comparisons p D K b) : UniformMultiplicationSpec
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.Universal.Tag` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.GeneratorInputRun.Ports` (definitions bundle `OAIQ684N003` of this split); `OAI.Computability.NearSquareRoot.UniformMultiplicationSpec` (definitions bundle `OAIQ684N004` of this split); `OAI.Computability.NearSquareRoot.GeneratorPipeline.symbolWord` (definitions bundle `OAIQ684N010` of this split); `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs`, `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.Comparisons` and `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.code` (definitions bundle `OAIQ684N016` of this split).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.uniform_of_procedures_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleGeneratorRace.lean (declaration OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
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
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_20.hex_8c.Def_OAIQ684N016

section

attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal ScheduleMachine Filter Uniform.IndexedSlot
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

theorem Programs.uniformMultiplicationSpec_q684 [Finite A] [Fintype I] [DecidableEq I] [DecidableEq A]
    (f : Programs A I) (p : Ports A I) (enum : Tag A I ≃ Fin (M+1))
    (eff : Computable (fun i => GeneratorPipeline.symbolWord enum (f.code i)))
    {D K b : ℕ} (runs : f.Comparisons p D K b) : UniformMultiplicationSpec := by
  sorry

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end
