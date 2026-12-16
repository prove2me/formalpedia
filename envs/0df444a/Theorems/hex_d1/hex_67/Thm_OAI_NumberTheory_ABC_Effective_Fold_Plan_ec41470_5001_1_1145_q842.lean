-- Prove2me | Theorems.hex_d1.hex_67.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_5001_1_1145_q842
-- name    : OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_1145_q842
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T01:47:00.408722+00:00
-- url     : https://prove2.me/theorems/d1676252-3de2-5a72-8feb-eb87f0c913fb
-- title:
--   OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_1145_q842: intermediate lemma from OpenAI, The abc conjecture
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_1145` of [lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ABC.Effective.Fold.Plan`, with `open ABC Decoder Transport Real`):
--
--   ```lean
--   theorem ec41470_5001_1_1145_q842 :
--       ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → Not (@LE.le Real Real.instLE (ec41470_5001_1_303 d₁ d₂ d₃) (ec41470_5001_1_289 p)) → False
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ABC.Decoder.G`, `OAI.NumberTheory.ABC.Decoder.PacketSys`, `OAI.NumberTheory.ABC.Effective.Params`, `OAI.NumberTheory.ABC.Effective.Fold.Pad` and `OAI.NumberTheory.ABC.Effective.Fold.Plan` (definitions bundle `OAIQ842AE000` of this split); `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_303` (definitions bundle `OAIQ842AE002` of this split); `OAI.NumberTheory.ABC.Effective.Fold.Plan.Path` (definitions bundle `OAIQ842AE009` of this split); `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_289` (definitions bundle `OAIQ842AE016` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ABC.Effective.Fold.Plan.paths_q842` of this split imports it.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean (declaration OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_1145)

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_cd.hex_73.Def_OAIQ842AE016

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

theorem ec41470_5001_1_1145_q842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.ABC.Effective.Params.s p) Int Int.instCommRing)) (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (d₁ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₁)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) d₁ → ∀ (d₂ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₂)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) d₂ → ∀ (d₃ : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast d₃)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))) → @OAI.NumberTheory.ABC.Effective.Fold.Plan.Path p r P b (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) d₃ → Not (@LE.le Real Real.instLE (ec41470_5001_1_303 d₁ d₂ d₃) (ec41470_5001_1_289 p)) → False := by
  sorry

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end
