-- Prove2me | Theorems.hex_85.hex_a4.Thm_OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_midpointWithFor_q684
-- name    : OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.midpointWithFor_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T04:51:08.51975+00:00
-- url     : https://prove2.me/theorems/85a4770a-a699-5696-8a20-3d929d4b1914
-- title:
--   OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.midpointWithFor_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.midpointWithFor` of [lean/OAI/Computability/NearSquareRoot/PhysicalWalshCompileSelected.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/PhysicalWalshCompileSelected.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch`, with `open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax PhysicalWalshNode`, `open PhysicalWalsh PhysicalWalshContext Pieces GeneratorSyntax CommonRegisters`):
--
--   ```lean
--   theorem midpointWithFor_q684 {Z : Type} [Primcodable Z] (s : ℕ → Raw) (hs : Computable s)
--       (good : ∀ j, (interpreted (s j)).Good (j+3) (2*(j+2)))
--       (flat : Z × Raw → Op → Cmd) (effective : Effective ltr (Function.uncurry flat))
--       (N : ℕ) (within : ∀ raw op, Within N (flat raw op)) :
--       ∃ (emit : Z × ℕ → Cmd) (R d : ℕ), Computable (dimensions ∘ s) ∧ Computable (rawPrecisionCutoff ∘ s) ∧
--         Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧ (∀ j, Within R (emit j)) ∧
--         ∃ sel : (j : ℕ) → Selected (j+3) (2*(j+2)) (s j), ∀ (z : Z) (j : ℕ),
--           let a := (dimensions (s j)).1
--           let W := (dimensions (s j)).2
--           ∀ (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ q, arena q ≤ scan q),
--             (∀ q, allowance (a+1) d q ≤ arena q) →
--             (∀ q, routeArena (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) q ≤ arena q) →
--             XorRuns (fun r => flat (z,r)) a W (s j).2 scan arena →
--             Body (by have := (sel j).wide; change 0 < (dimensions (s j)).2; omega)
--               (sel j).plan scan arena cost (emit (z,j))
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.CommonRegisters.Within` (definitions bundle `OAIQ684N001` of this split); `OAI.Computability.NearSquareRoot.GeneratorSyntax.Effective`, `OAI.Computability.NearSquareRoot.GeneratorSyntax.ltr`, `OAI.Computability.NearSquareRoot.KernelComputableDyadic.Code`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.Shape`, `OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.Op` and `OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.Raw` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.PhysicalWalshContext.routeArena`, `OAI.Computability.NearSquareRoot.KernelPass.Candidate.Good`, `OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.interpreted`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.Wire` and `OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.wire` (definitions bundle `OAIQ684N008` of this split); `OAI.Computability.NearSquareRoot.PhysicalWalshNode.coords`, `OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.rawPrecisionCutoff` and `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.dimensions` (definitions bundle `OAIQ684N014` of this split); `OAI.Computability.NearSquareRoot.PhysicalWalshNode.allowance` (definitions bundle `OAIQ684N016` of this split); `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.Selected` and `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.XorRuns` (definitions bundle `OAIQ684N020` of this split); `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.Body` (definitions bundle `OAIQ684N024` of this split); `OAI.Computability.IntegerMultiplication.Prog`, `OAI.Computability.IntegerMultiplication.Bits.Word`, `OAI.Computability.IntegerMultiplication.Code.Cmd`, `OAI.Computability.IntegerMultiplication.Code.Ltr`, `OAI.Computability.IntegerMultiplication.Code.Tally`, `OAI.Computability.IntegerMultiplication.Code.instCodecBool`, `OAI.Computability.IntegerMultiplication.Code.instCodecList`, `OAI.Computability.IntegerMultiplication.Code.instCodecProd` and `OAI.Computability.IntegerMultiplication.Code.instCodecUnit` (the published bundle `Def_OAIQ684E000`); `OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr` (the published bundle `Def_OAIQ684E003`).
--
--   **Used by.** The proofs of `OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_selectedWalshRowProfile_q684` and `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication` of this split import it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/PhysicalWalshCompileSelected.lean (declaration OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.midpointWithFor)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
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
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax PhysicalWalshNode
open PhysicalWalsh PhysicalWalshContext Pieces GeneratorSyntax CommonRegisters

theorem midpointWithFor_q684 {Z : Type} [Primcodable Z] (s : ℕ → Raw) (hs : Computable s)
    (good : ∀ j, (interpreted (s j)).Good (j+3) (2*(j+2)))
    (flat : Z × Raw → Op → Cmd) (effective : Effective ltr (Function.uncurry flat))
    (N : ℕ) (within : ∀ raw op, Within N (flat raw op)) :
    ∃ (emit : Z × ℕ → Cmd) (R d : ℕ), Computable (dimensions ∘ s) ∧ Computable (rawPrecisionCutoff ∘ s) ∧
      Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧ (∀ j, Within R (emit j)) ∧
      ∃ sel : (j : ℕ) → Selected (j+3) (2*(j+2)) (s j), ∀ (z : Z) (j : ℕ),
        let a := (dimensions (s j)).1
        let W := (dimensions (s j)).2
        ∀ (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ q, arena q ≤ scan q),
          (∀ q, allowance (a+1) d q ≤ arena q) →
          (∀ q, routeArena (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) q ≤ arena q) →
          XorRuns (fun r => flat (z,r)) a W (s j).2 scan arena →
          Body (by have := (sel j).wide; change 0 < (dimensions (s j)).2; omega)
            (sel j).plan scan arena cost (emit (z,j)) := by
  sorry

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end
