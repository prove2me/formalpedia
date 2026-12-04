-- Prove2me | Theorems.hex_8b.hex_70.Thm_OAI_Computability_NearSquareRoot_StagingFallback_runs_q684
-- name    : OAI.Computability.NearSquareRoot.StagingFallback.runs_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:57.18048+00:00
-- url     : https://prove2.me/theorems/8b70e139-9d8a-516e-8dc6-ae4602cb8c44
-- title:
--   OAI.Computability.NearSquareRoot.StagingFallback.runs_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.StagingFallback.runs` of [lean/OAI/Computability/NearSquareRoot/ScheduleStagingFallback.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleStagingFallback.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.StagingFallback`, with `open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline`, `open ChunkControl (Driver)`, `open ChunkTask ChunkLoop ScheduleMachine`, `open scoped Classical`):
--
--   ```lean
--   theorem runs_q684 (d : Driver) (I : Type) (n : ℕ) (u : ScheduleMachine.Input n) :
--       let p := ports d I
--       let x := xbits u
--       let y := ybits u
--       ∃ t z, t+1 ≤ time*(n+1)^2 ∧ FencedRun (machine d I) (fun _ => -((space*(n+1):ℕ):ℤ))
--           (fun _ => ((space*(n+1):ℕ):ℤ)) (initialConfig start p.inp p.bit p.sep p.blank x y) t z ∧
--         advance (machine d I) z = none ∧ z.tape p.out = Tape.loaded p.blank ((Lea.answer (x,y)).map p.bit)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.FencedRun`, `OAI.Computability.NearSquareRoot.ChunkControl.Driver`, `OAI.Computability.NearSquareRoot.ScheduleMachine.Input`, `OAI.Computability.NearSquareRoot.ScheduleMachine.xbits` and `OAI.Computability.NearSquareRoot.ScheduleMachine.ybits` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.GeneratorInputRun.Ports` (definitions bundle `OAIQ684N003` of this split); `OAI.Computability.NearSquareRoot.StagingProtection.Cell` (definitions bundle `OAIQ684N014` of this split); `OAI.Computability.IntegerMultiplication.Lea.answer` (definitions bundle `OAIQ684N018` of this split); `OAI.Computability.NearSquareRoot.StagingFallback.Axes`, `OAI.Computability.NearSquareRoot.StagingFallback.PC`, `OAI.Computability.NearSquareRoot.StagingFallback.machine`, `OAI.Computability.NearSquareRoot.StagingFallback.ports`, `OAI.Computability.NearSquareRoot.StagingFallback.space`, `OAI.Computability.NearSquareRoot.StagingFallback.start` and `OAI.Computability.NearSquareRoot.StagingFallback.time` (definitions bundle `OAIQ684N021` of this split); `OAI.Computability.IntegerMultiplication.TM.Config`, `OAI.Computability.IntegerMultiplication.TM.Tape`, `OAI.Computability.IntegerMultiplication.TM.advance` and `OAI.Computability.IntegerMultiplication.TM.Tape.loaded` (the published bundle `Def_OAIIntMulTapeModel`); `OAI.Computability.NearSquareRoot.initialConfig` (the published bundle `Def_OAIIntMulTapes`).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.Generator.Staged.comparisons_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleStagingFallback.lean (declaration OAI.Computability.NearSquareRoot.StagingFallback.runs)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_38.hex_30.Def_OAIQ684N018
import Definitions.hex_a4.hex_c7.Def_OAIQ684N021

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingFallback

open IntegerMultiplication TM Code Bits CommonAlphabet CommonAlphabet.Pipeline
open ChunkControl (Driver)
open ChunkTask ChunkLoop ScheduleMachine

noncomputable section
open scoped Classical

theorem runs_q684 (d : Driver) (I : Type) (n : ℕ) (u : ScheduleMachine.Input n) :
    let p := ports d I
    let x := xbits u
    let y := ybits u
    ∃ t z, t+1 ≤ time*(n+1)^2 ∧ FencedRun (machine d I) (fun _ => -((space*(n+1):ℕ):ℤ))
        (fun _ => ((space*(n+1):ℕ):ℤ)) (initialConfig start p.inp p.bit p.sep p.blank x y) t z ∧
      advance (machine d I) z = none ∧ z.tape p.out = Tape.loaded p.blank ((Lea.answer (x,y)).map p.bit) := by
  sorry

end
end StagingFallback

end NearSquareRoot
end Computability
end OAI
end
