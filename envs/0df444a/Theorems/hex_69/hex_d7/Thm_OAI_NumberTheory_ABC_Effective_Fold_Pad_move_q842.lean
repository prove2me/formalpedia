-- Prove2me | Theorems.hex_69.hex_d7.Thm_OAI_NumberTheory_ABC_Effective_Fold_Pad_move_q842
-- name    : OAI.NumberTheory.ABC.Effective.Fold.Pad.move_q842
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T01:20:19.125141+00:00
-- url     : https://prove2.me/theorems/69d70532-7405-591b-b461-05c6b8510b8f
-- title:
--   OAI.NumberTheory.ABC.Effective.Fold.Pad.move_q842: intermediate lemma from OpenAI, The abc conjecture
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ABC.Effective.Fold.Pad.move` of [lean/OAI/NumberTheory/ABC/Effective/Fold/ElementaryMove.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/ElementaryMove.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ABC.Effective.Fold.Pad`, with `open ABC.Transport ABC.Decoder`, `open Hermite Real`):
--
--   ```lean
--   lemma move_q842 (k : Fin p.s) (g : G p.s ℤ) (t : ℤ) :
--       b.routing.ride
--         (fun j : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν => g * simple k (j.1.val : ℤ))
--         (fun j => g * simple k (t + j.1.val))
--         moveCost(t) totalLeak
--   ```
--
--   **Definitions.** The statement is written with `OAI.LinearAlgebra.Unitriangular.instMul`, `OAI.NumberTheory.ABC.Decoder.G`, `OAI.NumberTheory.ABC.Decoder.PacketSys`, `OAI.NumberTheory.ABC.Decoder.simple`, `OAI.NumberTheory.ABC.Effective.Params`, `OAI.NumberTheory.ABC.Scale.a`, `OAI.NumberTheory.ABC.Decoder.PacketSys.Strong`, `OAI.NumberTheory.ABC.Effective.Fold.Pad`, `OAI.NumberTheory.ABC.Effective.Fold.labelCost`, `OAI.NumberTheory.ABC.Effective.Params.Label`, `OAI.NumberTheory.ABC.Effective.Params.primes`, `OAI.NumberTheory.ABC.Effective.Params.σ`, `OAI.NumberTheory.ABC.Transport.Hermite.Fits`, `OAI.NumberTheory.ABC.Transport.Hermite.Slot`, `OAI.NumberTheory.ABC.Transport.Routing`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.Affordable`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.cost` and `OAI.NumberTheory.ABC.Effective.Fold.Pad.routing` (definitions bundle `OAIQ842AE000` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ABC.Effective.Fold.Pad.canMove_q842` of this split imports it.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/ElementaryMove.lean (declaration OAI.NumberTheory.ABC.Effective.Fold.Pad.move)

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000

section

attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

variable (b : Pad p P L) (str : P.Strong p.σ.a p.q)
  (fit : Fits p.s p.σ.a σ p.q m ν) (A : Affordable p m ν)
include str fit A

local notation "baseLeak" => 10 * (p.s : ℝ) ^ 3 * σ / p.σ.a
local notation "totalLeak" => baseLeak + 1 / p.X ^ 40
local notation "moveCost(" t ")" => labelCost (cost m ν t) (p.q * p.X ^ 600)

lemma move_q842 (k : Fin p.s) (g : G p.s ℤ) (t : ℤ) :
    b.routing.ride
      (fun j : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν => g * simple k (j.1.val : ℤ))
      (fun j => g * simple k (t + j.1.val))
      moveCost(t) totalLeak := by
  sorry

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end
