-- Prove2me | Theorems.hex_69.hex_ba.Thm_OAI_NumberTheory_ABC_Effective_Fold_repair_q842
-- name    : OAI.NumberTheory.ABC.Effective.Fold.repair_q842
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T01:28:44.808178+00:00
-- url     : https://prove2.me/theorems/69ba1790-116e-5594-a737-a45da63de61a
-- title:
--   OAI.NumberTheory.ABC.Effective.Fold.repair_q842: intermediate lemma from OpenAI, The abc conjecture
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ABC.Effective.Fold.repair` of [lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ABC.Effective.Fold`, with `open ABC Decoder Transport`, `open scoped Pointwise`, `open Real (log)`, `open BoxAux Hermite`):
--
--   ```lean
--   lemma repair_q842 (ℓ : p.primes) {x y : G p.s ℤ} (hx : Tiny (p.X ^ 10) x)
--       (hy : Tiny (p.X ^ 10) y) (hxy : reduceHom p.s ℓ x = reduceHom p.s ℓ y) :
--       IdTrip P ℓ (fun b : Idx => b.1.val * x) (fun b => b.1.val * y)
--         (p.q * p.X ^ 200) (1 / p.X ^ 50)
--   ```
--
--   **Definitions.** The statement is written with `OAI.LinearAlgebra.Unitriangular.instMonoid`, `OAI.LinearAlgebra.Unitriangular.instMul`, `OAI.NumberTheory.ABC.Decoder.G`, `OAI.NumberTheory.ABC.Decoder.PacketSys`, `OAI.NumberTheory.ABC.Effective.Params`, `OAI.NumberTheory.ABC.Scale.a`, `OAI.NumberTheory.ABC.Transport.Box`, `OAI.NumberTheory.ABC.Decoder.PacketSys.Strong`, `OAI.NumberTheory.ABC.Effective.Fold.IdTrip`, `OAI.NumberTheory.ABC.Effective.Fold.Tiny`, `OAI.NumberTheory.ABC.Effective.Fold.reduceHom`, `OAI.NumberTheory.ABC.Effective.Params.primes`, `OAI.NumberTheory.ABC.Effective.Params.σ`, `OAI.NumberTheory.ABC.Transport.Box.instFintype`, `OAI.NumberTheory.ABC.Transport.Box.val`, `OAI.NumberTheory.ABC.Transport.Hermite.Fits` and `OAI.NumberTheory.ABC.Transport.Hermite.Slot` (definitions bundle `OAIQ842AE000` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ABC.Effective.Fold.exists_pad_q842` of this split imports it.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean (declaration OAI.NumberTheory.ABC.Effective.Fold.repair)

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

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

local notation "W" => p.X ^ 20
local notation "Idx" => Box p.s L × Slot m ν

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

variable (hP : P.Strong p.σ.a p.q)
include hP

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma repair_q842 (ℓ : p.primes) {x y : G p.s ℤ} (hx : Tiny (p.X ^ 10) x)
    (hy : Tiny (p.X ^ 10) y) (hxy : reduceHom p.s ℓ x = reduceHom p.s ℓ y) :
    IdTrip P ℓ (fun b : Idx => b.1.val * x) (fun b => b.1.val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50) := by
  sorry

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end
