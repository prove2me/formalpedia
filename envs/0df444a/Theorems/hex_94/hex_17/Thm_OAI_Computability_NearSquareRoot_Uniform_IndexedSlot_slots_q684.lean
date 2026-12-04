-- Prove2me | Theorems.hex_94.hex_17.Thm_OAI_Computability_NearSquareRoot_Uniform_IndexedSlot_slots_q684
-- name    : OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.slots_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:56.363751+00:00
-- url     : https://prove2.me/theorems/9417c2c6-d60e-52d4-89fa-719da7a7c6b4
-- title:
--   OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.slots_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.slots` of [lean/OAI/Computability/NearSquareRoot/ScheduleInterpreterSlots.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleInterpreterSlots.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.Uniform.IndexedSlot`, with `open IntegerMultiplication TM SlotLayout`):
--
--   ```lean
--   theorem slots_q684 [Finite A] (m : Rule A Q I) (start : Q) (input : I → Tape A)
--       (idx src : I) (distinct : src ≠ idx) (blank mark : A) (rawBit : Bool → A)
--       (lit : PublishedAttempt.Symbol A) (bit : Bool → PublishedAttempt.Symbol A)
--       (decode : A → Option Bool) (empty : decode blank = none) (digits : ∀ b, decode (rawBit b) = some b)
--       (lo hi : I → ℤ) (inputOrigin : ∀ j, (input j).pos = 0) (fits : ∀ j, lo j ≤ 0 ∧ 0 ≤ hi j)
--       (pristine : (input src).absolute = fun _ => blank) (P : List Bool → Prop) (N : ℕ)
--       (i a : ℕ) (correct : ∀ {t y}, Trace (advance m) (_root_.OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw start input idx blank mark i) t y →
--         advance m y = none → ∃ z : List Bool, z.length ≤ N ∧ P z ∧ whole blank (z.map rawBit) (y.tape src)) :
--       let R := SlotCost.radius I (∑ j, (hi j+1-lo j).toNat) N i a
--       ScheduleMachine.AttemptReturns (none,lit) (some true,lit) entry
--         (executor m start idx src blank mark decode bit) accepted
--         (work start input idx blank mark lit lo hi 0 0) (fun _ => -(R : ℤ)) (fun _ => R)
--         (fun _ y => ∃ z, P z ∧ whole (none,lit) (z.map fun b => (none,bit b)) (y.tape (.inr none)))
--         (answer m start input idx blank mark lo hi) (fun j e => 120*(2^e+j+e+1)) i a
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.Uniform.Fence.Symbol` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.ScheduleMachine.Index` and `OAI.Computability.NearSquareRoot.Uniform.SlotLayout.Bank` (definitions bundle `OAIQ684N003` of this split); `OAI.Computability.NearSquareRoot.ScheduleMachine.PC` and `OAI.Computability.NearSquareRoot.Uniform.SlotCost.radius` (definitions bundle `OAIQ684N004` of this split); `OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.Symbol` (definitions bundle `OAIQ684N009` of this split); `OAI.Computability.NearSquareRoot.ScheduleMachine.AttemptReturns`, `OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.PC`, `OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.accepted`, `OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.answer`, `OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.entry` and `OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw` (definitions bundle `OAIQ684N010` of this split); `OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.executor` and `OAI.Computability.NearSquareRoot.Uniform.SlotLayout.work` (definitions bundle `OAIQ684N016` of this split); `OAI.Computability.IntegerMultiplication.Trace`, `OAI.Computability.IntegerMultiplication.TM.Config`, `OAI.Computability.IntegerMultiplication.TM.Rule`, `OAI.Computability.IntegerMultiplication.TM.Tape`, `OAI.Computability.IntegerMultiplication.TM.advance`, `OAI.Computability.IntegerMultiplication.TM.whole` and `OAI.Computability.IntegerMultiplication.TM.Tape.absolute` (the published bundle `Def_OAIIntMulTapeModel`).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleInterpreterSlots.lean (declaration OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.slots)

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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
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
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_20.hex_8c.Def_OAIQ684N016

section

attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot
open IntegerMultiplication TM SlotLayout
variable {A Q I : Type} [Fintype I] [DecidableEq I]

theorem slots_q684 [Finite A] (m : Rule A Q I) (start : Q) (input : I → Tape A)
    (idx src : I) (distinct : src ≠ idx) (blank mark : A) (rawBit : Bool → A)
    (lit : PublishedAttempt.Symbol A) (bit : Bool → PublishedAttempt.Symbol A)
    (decode : A → Option Bool) (empty : decode blank = none) (digits : ∀ b, decode (rawBit b) = some b)
    (lo hi : I → ℤ) (inputOrigin : ∀ j, (input j).pos = 0) (fits : ∀ j, lo j ≤ 0 ∧ 0 ≤ hi j)
    (pristine : (input src).absolute = fun _ => blank) (P : List Bool → Prop) (N : ℕ)
    (i a : ℕ) (correct : ∀ {t y}, Trace (advance m) (_root_.OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw start input idx blank mark i) t y →
      advance m y = none → ∃ z : List Bool, z.length ≤ N ∧ P z ∧ whole blank (z.map rawBit) (y.tape src)) :
    let R := SlotCost.radius I (∑ j, (hi j+1-lo j).toNat) N i a
    ScheduleMachine.AttemptReturns (none,lit) (some true,lit) entry
      (executor m start idx src blank mark decode bit) accepted
      (work start input idx blank mark lit lo hi 0 0) (fun _ => -(R : ℤ)) (fun _ => R)
      (fun _ y => ∃ z, P z ∧ whole (none,lit) (z.map fun b => (none,bit b)) (y.tape (.inr none)))
      (answer m start input idx blank mark lo hi) (fun j e => 120*(2^e+j+e+1)) i a := by
  sorry

end Uniform.IndexedSlot

end NearSquareRoot
end Computability
end OAI
end
