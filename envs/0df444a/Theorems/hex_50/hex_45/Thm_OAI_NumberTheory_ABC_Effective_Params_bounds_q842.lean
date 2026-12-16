-- Prove2me | Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
-- name    : OAI.NumberTheory.ABC.Effective.Params.bounds_q842
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T01:21:40.542637+00:00
-- url     : https://prove2.me/theorems/504550e3-10ba-57cb-89de-1728039264af
-- title:
--   OAI.NumberTheory.ABC.Effective.Params.bounds_q842: intermediate lemma from OpenAI, The abc conjecture
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ABC.Effective.Params.bounds` of [lean/OAI/NumberTheory/ABC/Effective/Bounds.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Bounds.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ABC.Effective.Params`, with `open Real`):
--
--   ```lean
--   lemma bounds_q842 :
--       10 ^ 10 ≤ (P.s : ℝ) ∧
--       exp ((P.s : ℝ) ^ 300) ≤ P.k ∧
--       exp ((P.k : ℝ) ^ 10000) ≤ P.X ∧
--       P.H = P.X ^ 1000 ∧
--       P.H ^ 3 ≤ P.q ∧
--       (P.q : ℝ) ≤ P.H ^ 4 ∧
--       (P.T : ℝ) = (1 / (P.s : ℝ)^3) * (P.k : ℝ)^6 * P.q ∧
--       P.σ.S = P.s ∧ P.σ.n = P.k ^ 6 ∧ P.Q = P.k ^ 3
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ABC.Effective.Params`, `OAI.NumberTheory.ABC.Scale`, `OAI.NumberTheory.ABC.Effective.Params.Q` and `OAI.NumberTheory.ABC.Effective.Params.σ` (definitions bundle `OAIQ842AE000` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.ABC.Effective.Assembly.criterion_of_transport_q842`, `OAI.NumberTheory.ABC.Effective.Assembly.network_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.wrap_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3725_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3731_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3733_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3737_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3749_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4026_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4035_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4072_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4074_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4092_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4093_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3772_1_3339_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3772_1_3349_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_4617_1_777_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_5001_1_1145_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_6894_1g1_431_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_1652_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_1638_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7169_1_905_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.leg_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.paths_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.realize_q842`, `OAI.NumberTheory.ABC.Effective.Fold.card_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3744_1_1139_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_1432_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5746_1_663_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7363_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7364_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7855_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8000_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8059_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8171_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8172_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8268_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8341_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8445_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8478_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8479_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8557_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8591_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8622_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8643_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8646_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8652_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8660_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8676_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8680_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8770_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8772_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9112_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9113_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9116_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9168_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9282_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9284_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_6347_1_1636_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_6711_1g1_1451_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_7351_1g4_612_q842`, `OAI.NumberTheory.ABC.Effective.Fold.exists_pad_q842`, `OAI.NumberTheory.ABC.Effective.Fold.letter_q842`, `OAI.NumberTheory.ABC.Effective.Fold.repair_q842`, `OAI.NumberTheory.ABC.Effective.Fold.stable_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_447_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3359_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3395_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3580_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3618_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3632_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3776_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3890_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3891_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3899_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3901_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3938_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4045_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4048_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4055_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4059_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4065_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4067_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4069_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4071_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4073_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4076_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4077_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_558_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2824_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2836_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4102_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4866_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4870_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4892_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4911_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4922_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4929_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4932_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4938_q842`, `OAI.NumberTheory.ABC.Effective.Price.height_gap_q842`, `OAI.NumberTheory.ABC.Effective.Price.tall_height_q842`, `OAI.NumberTheory.ABC.Effective.Price.transfer_cost_le_card_primes_q842` and `OAI.NumberTheory.ABC.Effective.log_radical_bound` of this split import it.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Bounds.lean (declaration OAI.NumberTheory.ABC.Effective.Params.bounds)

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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Params

open Real
variable (P : Params)

lemma bounds_q842 :
    10 ^ 10 ≤ (P.s : ℝ) ∧
    exp ((P.s : ℝ) ^ 300) ≤ P.k ∧
    exp ((P.k : ℝ) ^ 10000) ≤ P.X ∧
    P.H = P.X ^ 1000 ∧
    P.H ^ 3 ≤ P.q ∧
    (P.q : ℝ) ≤ P.H ^ 4 ∧
    (P.T : ℝ) = (1 / (P.s : ℝ)^3) * (P.k : ℝ)^6 * P.q ∧
    P.σ.S = P.s ∧ P.σ.n = P.k ^ 6 ∧ P.Q = P.k ^ 3 := by
  sorry

end OAI.NumberTheory.ABC.Effective.Params
end
end
