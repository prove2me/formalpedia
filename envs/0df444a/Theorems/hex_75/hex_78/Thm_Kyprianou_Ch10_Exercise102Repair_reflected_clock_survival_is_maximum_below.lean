-- Prove2me | Theorems.hex_75.hex_78.Thm_Kyprianou_Ch10_Exercise102Repair_reflected_clock_survival_is_maximum_below
-- name    : Kyprianou.Ch10.Exercise102Repair.reflected_clock_survival_is_maximum_below
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:22:53.188817+00:00
-- url     : https://prove2.me/theorems/7578a0ec-3992-539b-a5b4-e02fb0cac58c
-- title:
--   Survival at the exponential clock is the reflected exponential maximum staying below the start
-- statement:
--   The reflected maximum has its exponential law. The strict opening and closing distinctions have probability zero under this independent clock.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Exponential

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.reflected_clock_survival_is_maximum_below {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : Time) (hx : 0 < x)
    {F : Filtration Time m} (R : AvramDividend.Classical.SpectrallyNegativeLevy (X.law (x : ℝ)) F)
    (hR : ∀ t w, R.X t w = X.path 0 w-X.path t w)
    (q lam : ℝ) (hq : 0 < q) (hlam : 0 < lam) (hroot : R.ψ lam = q) :
    let M : Ω × ℝ → ℝ := fun p => AvramDividend.Classical.runningSup R p.2.toNNReal p.1
    let Pq := (X.law (x : ℝ)).prod (expMeasure q)
    Pq.map M = expMeasure lam ∧
      (∀ᵐ p ∂Pq, (p.2.toNNReal : Mass) < Levy.firstStrictNegative X.path p.1 ↔ M p < (x : ℝ)) := by sorry
