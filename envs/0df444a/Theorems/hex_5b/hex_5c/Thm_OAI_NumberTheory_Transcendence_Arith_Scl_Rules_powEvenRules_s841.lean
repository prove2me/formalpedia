-- Prove2me | Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
-- name    : OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T10:49:20.230952+00:00
-- url     : https://prove2.me/theorems/5b5c7558-242a-5e56-84a2-54215f28b7eb
-- title:
--   OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841: intermediate lemma from OpenAI, Algebraic independence of odd zeta values
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules` of [lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Arith.Scl.Rules`):
--
--   ```lean
--   theorem powEvenRules_s841 (x : ℝ) (n : ℕ) (hn : Even n) :
--       0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n)
--   ```
--
--   **Used by.** The proofs of `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18233_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18715_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18721_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19303_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19354_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19506_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19507_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19592_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23251_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23400_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23416_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23422_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23449_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23478_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23492_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23494_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23499_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23521_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23527_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23531_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23718_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23720_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23862_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23903_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24113_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24117_s841`, `OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_10895_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11266_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11295_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11394_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11396_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11415_s841`, `OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11423_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.M_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Y_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bit_size_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bridge_step_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.charge_floor_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.chips_fit_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.close_family_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1936_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1937_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_1003_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2176_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1778_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1809_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8209_1_2113_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2064_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2065_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_28_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.family_height_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.gas_le_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_bound_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_obstruction_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.obstruction_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.one_le_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota_s841`, `OAI.NumberTheory.Transcendence.Mobile.Layout.shift_le_s841` and `OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep_s841` of this split import it.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean (declaration OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules)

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

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

section

theorem powEvenRules_s841 (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) := by
  sorry

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

end
