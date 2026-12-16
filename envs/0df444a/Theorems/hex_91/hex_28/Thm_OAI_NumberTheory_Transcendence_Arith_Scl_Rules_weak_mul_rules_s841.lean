-- Prove2me | Theorems.hex_91.hex_28.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules_s841
-- name    : OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s841
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T11:15:19.531508+00:00
-- url     : https://prove2.me/theorems/91286fa6-e9cd-5c50-a12b-dc12f082bfa5
-- title:
--   OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s841: intermediate lemma from OpenAI, Algebraic independence of odd zeta values
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules` of [lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Arith.Scl.Rules`):
--
--   ```lean
--   theorem weak_mul_rules_s841 (b : Bool) (x y : ℝ) :
--       (1 ≤ y → L b (x * y) ≤ L b x +ₗ L b y) ∧
--       (1 ≤ x → L b (x * y) ≤ L b x +ₗ L b y)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add` (definitions bundle `OAIQ841OZ000` of this split); `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L` (definitions bundle `OAIQ841OZ001` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18712_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18713_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19669_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.M_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Y_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1937_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2212_s841` and `OAI.NumberTheory.Transcendence.Mobile.Layout.gas_le_s841` of this split import it.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean (declaration OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules)

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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
import Definitions.hex_9f.hex_c1.Def_OAIQ841OZ000
import Definitions.hex_b1.hex_db.Def_OAIQ841OZ001

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add

section

theorem weak_mul_rules_s841 (b : Bool) (x y : ℝ) :
    (1 ≤ y → L b (x * y) ≤ L b x +ₗ L b y) ∧
    (1 ≤ x → L b (x * y) ≤ L b x +ₗ L b y) := by
  sorry

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

end
