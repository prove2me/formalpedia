-- Prove2me | Theorems.hex_82.hex_9e.Thm_OAI_Computability_NearSquareRoot_Generator_Staged_comparisons_q684
-- name    : OAI.Computability.NearSquareRoot.Generator.Staged.comparisons_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:58.441581+00:00
-- url     : https://prove2.me/theorems/829ee18d-926b-5d24-ab74-09ec05cabaae
-- title:
--   OAI.Computability.NearSquareRoot.Generator.Staged.comparisons_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.Generator.Staged.comparisons` of [lean/OAI/Computability/NearSquareRoot/ScheduleStagingComparisons.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleStagingComparisons.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.Generator.Staged`, with `open IntegerMultiplication TM CommonAlphabet Filter ScheduleMachine GeneratorInputRun`, `open ChunkControl (Driver)`, `open scoped Classical`):
--
--   ```lean
--   theorem comparisons_q684 {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type}
--       (d : Driver) (C : ℕ) (ctl : StagingLiteral.Spec d C)
--       (q : ∀ j, CNumbering (Q j)) (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)
--       (T S : ℕ → ℕ → ℕ)
--       (all : ∀ j, StagingCall.Computes (g j) (e j) Lea.answer (T j) (S j))
--       (good : ∀ h : ℕ, ∃ (j L : ℕ) (A : ℝ), 0 ≤ A ∧
--         (∀ᶠ n : ℕ in atTop, S (j+1) n ≤ L*(n+1)) ∧
--         ∀ᶠ n : ℕ in atTop, (T (j+1) n : ℝ) ≤ A*n*logScale n^((1:ℝ)/2+1/(h+2:ℝ))) :
--       (programs d C q g e).Comparisons (StagingFallback.ports d I) (coverage d I C) StagingFallback.time 2
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.ChunkControl.Driver`, `OAI.Computability.NearSquareRoot.CommonAlphabet.CNumbering`, `OAI.Computability.NearSquareRoot.CommonAlphabet.Pipeline.Index` and `OAI.Computability.NearSquareRoot.CommonAlphabet.Public.Letter` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.StagingProtection.Cell` (definitions bundle `OAIQ684N014` of this split); `OAI.Computability.NearSquareRoot.StagingCall.Computes` and `OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.Comparisons` (definitions bundle `OAIQ684N016` of this split); `OAI.Computability.IntegerMultiplication.Lea.answer` (definitions bundle `OAIQ684N018` of this split); `OAI.Computability.NearSquareRoot.StagingFallback.Axes`, `OAI.Computability.NearSquareRoot.StagingFallback.ports`, `OAI.Computability.NearSquareRoot.StagingFallback.time`, `OAI.Computability.NearSquareRoot.Generator.Staged.coverage` and `OAI.Computability.NearSquareRoot.Generator.Staged.programs` (definitions bundle `OAIQ684N021` of this split); `OAI.Computability.NearSquareRoot.StagingLiteral.Spec` (definitions bundle `OAIQ684N024` of this split); `OAI.Computability.IntegerMultiplication.TM.Rule` (the published bundle `Def_OAIIntMulTapeModel`); `OAI.Computability.NearSquareRoot.logScale` (the published bundle `Def_OAIIntMulTapes`).
--
--   **Used by.** The proofs of `OAI_Computability_NearSquareRoot_FixedCandidate_ArenaFiles_uniformMultiplicationSpec_q684` and `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.uniform_of_procedures_q684` of this split import it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleStagingComparisons.lean (declaration OAI.Computability.NearSquareRoot.Generator.Staged.comparisons)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged

open IntegerMultiplication TM CommonAlphabet Filter ScheduleMachine GeneratorInputRun
open ChunkControl (Driver)
open scoped Classical

theorem comparisons_q684 {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type}
    (d : Driver) (C : ℕ) (ctl : StagingLiteral.Spec d C)
    (q : ∀ j, CNumbering (Q j)) (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)
    (T S : ℕ → ℕ → ℕ)
    (all : ∀ j, StagingCall.Computes (g j) (e j) Lea.answer (T j) (S j))
    (good : ∀ h : ℕ, ∃ (j L : ℕ) (A : ℝ), 0 ≤ A ∧
      (∀ᶠ n : ℕ in atTop, S (j+1) n ≤ L*(n+1)) ∧
      ∀ᶠ n : ℕ in atTop, (T (j+1) n : ℝ) ≤ A*n*logScale n^((1:ℝ)/2+1/(h+2:ℝ))) :
    (programs d C q g e).Comparisons (StagingFallback.ports d I) (coverage d I C) StagingFallback.time 2 := by
  sorry

end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end
