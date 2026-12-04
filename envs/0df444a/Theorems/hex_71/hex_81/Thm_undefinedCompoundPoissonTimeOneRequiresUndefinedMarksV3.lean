-- Prove2me | Theorems.hex_71.hex_81.Thm_undefinedCompoundPoissonTimeOneRequiresUndefinedMarksV3
-- name    : undefinedCompoundPoissonTimeOneRequiresUndefinedMarksV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:57:58.32815+00:00
-- url     : https://prove2.me/theorems/71814ce4-3b32-52eb-a22d-3cb349da6820
-- title:
--   Undefined positive and negative compound-Poisson moments force both mark moments to diverge
-- statement:
--   For any nonnegative subadditive payoff vanishing at zero, bound the payoff on the total claim by the sum of mark payoffs. The jump count is independent of the entire mark sequence and has mean equal to the positive rate. Tonelli gives a bound by the rate times the single-mark integral. Applying this both to the positive part and to the negative part shows that an undefined time-one mean requires both mark moments to be infinite.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.2; independently stopped nonnegative sums

import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Mathlib
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Theorems.hex_46.hex_c7.Thm_AvramDividend_Classical_avram_a06_compound_jumpCount_measurable_public
import Theorems.hex_5d.hex_29.Thm_levy_foundations_compoundPoissonJumpCountLaw
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem undefinedCompoundPoissonTimeOneRequiresUndefinedMarksV3
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ W : ℕ → Ω → ℝ) (r : NNReal) (hr : 0 < r) (F : Measure ℝ)
    (hd : IsCompoundPoissonDriver τ W r F P)
    (hp : (∫⁻ w, ENNReal.ofReal (compoundPoisson 0 τ W 1 w) ∂P) = ⊤)
    (hn : (∫⁻ w, ENNReal.ofReal (-compoundPoisson 0 τ W 1 w) ∂P) = ⊤) :
    Kyprianou.Ch07.HasUndefinedIIDMarkMean F := by
  sorry
