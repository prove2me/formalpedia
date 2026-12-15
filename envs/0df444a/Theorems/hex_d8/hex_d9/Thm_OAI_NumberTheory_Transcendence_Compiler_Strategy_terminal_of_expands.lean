-- Prove2me | Theorems.hex_d8.hex_d9.Thm_OAI_NumberTheory_Transcendence_Compiler_Strategy_terminal_of_expands
-- name    : OAI.NumberTheory.Transcendence.Compiler.Strategy.terminal_of_expands
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T14:36:34.756588+00:00
-- url     : https://prove2.me/theorems/d8d93274-a7c5-5192-98d7-166e2fae3bf1
-- title:
--   OAI.NumberTheory.Transcendence.Compiler.Strategy.terminal_of_expands: intermediate lemma from OpenAI, The conjectures of Leopoldt and Gross-Kuz'min
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`, `OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`, `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt` and `OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The conjectures of Leopoldt and Gross-Kuz'min*, OpenAI Math Release, December 11, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Compiler.Strategy.terminal_of_expands` of [lean/OAI/NumberTheory/Transcendence/Compiler/Spec.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Compiler/Spec.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Compiler`, with `open MatrixApprox`, `open Tensor.Sensor`, `open scoped Kronecker`, `open MumfordTate.L (layout)`):
--
--   ```lean
--   theorem Strategy.terminal_of_expands {s : Setup} (G : Strategy s)
--       {S Y M Y' M' D : Type}
--       [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
--       {W : S → D → ℂ} {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
--       {K : Kernel D (Y' × M') (Y × M)} {t r : ℝ} {n d : ℕ} {g : ℝ}
--       (h : Expands W K A)
--       (hs : (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b)
--       (hy : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
--       (hy' : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
--       (hk : K.LowDeg n) (hn : (n : ℝ) ≤ Real.exp s.Λ * s.k)
--       (ha : Real.log K.size ^ 4 ≤ Real.log s.k)
--       (hc : Samples.Covered d g W) (hd : d ≤ s.b)
--       (hg : g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k))
--       (ht : t ≤ 1) (hr : r ≤ s.budget) :
--       G.lost t r (layout A)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Compiler.Expands`, `OAI.NumberTheory.Transcendence.Compiler.Kernel`, `OAI.NumberTheory.Transcendence.Compiler.Setup`, `OAI.NumberTheory.Transcendence.Compiler.Strategy`, `OAI.NumberTheory.Transcendence.Compiler.Kernel.LowDeg`, `OAI.NumberTheory.Transcendence.Compiler.Kernel.size`, `OAI.NumberTheory.Transcendence.Compiler.Samples.Covered`, `OAI.NumberTheory.Transcendence.Compiler.Setup.b`, `OAI.NumberTheory.Transcendence.Compiler.Setup.budget`, `OAI.NumberTheory.Transcendence.Compiler.Setup.cost`, `OAI.NumberTheory.Transcendence.Compiler.Setup.h`, `OAI.NumberTheory.Transcendence.MumfordTate.L.layout` and `OAI.NumberTheory.Transcendence.Tensor.Sensor.Game.lost` (definitions bundle `OAIQ840LP000` of this split).
--
--   **Used by.** The proofs of `OAI_NumberTheory_Transcendence_Mobile_Layout_down_terminal` and `OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse` of this split import it.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross-Kuz'min, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Compiler/Spec.lean (declaration OAI.NumberTheory.Transcendence.Compiler.Strategy.terminal_of_expands)

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_6d.hex_b3.Def_OAIQ840LP000

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Compiler

open MumfordTate.L (layout)

theorem Strategy.terminal_of_expands {s : Setup} (G : Strategy s)
    {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ} {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {K : Kernel D (Y' × M') (Y × M)} {t r : ℝ} {n d : ℕ} {g : ℝ}
    (h : Expands W K A)
    (hs : (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b)
    (hy : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hy' : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hk : K.LowDeg n) (hn : (n : ℝ) ≤ Real.exp s.Λ * s.k)
    (ha : Real.log K.size ^ 4 ≤ Real.log s.k)
    (hc : Samples.Covered d g W) (hd : d ≤ s.b)
    (hg : g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k))
    (ht : t ≤ 1) (hr : r ≤ s.budget) :
    G.lost t r (layout A) := by
  sorry

end Compiler
end OAI.NumberTheory.Transcendence
end
end
end
