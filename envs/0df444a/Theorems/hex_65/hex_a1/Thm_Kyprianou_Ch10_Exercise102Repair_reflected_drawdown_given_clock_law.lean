-- Prove2me | Theorems.hex_65.hex_a1.Thm_Kyprianou_Ch10_Exercise102Repair_reflected_drawdown_given_clock_law
-- name    : Kyprianou.Ch10.Exercise102Repair.reflected_drawdown_given_clock_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:49:04.979801+00:00
-- url     : https://prove2.me/theorems/65a10c2d-39c4-505a-92c0-bdeb4571c88b
-- title:
--   The reflected drawdown has the given-clock original supremum law
-- statement:
--   Use actual exponential-time reversal, remove the endpoint through countable discontinuities, and then transfer to the named independent clock.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Exponential

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (runningSup)
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.reflected_drawdown_given_clock_law {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x q : Time) (hq : 0 < q)
    {F : Filtration Time m} (R : AvramDividend.Classical.SpectrallyNegativeLevy (X.law (x : ℝ)) F)
    (hR : ∀ t w, R.X t w = X.path 0 w-X.path t w)
    (e : Ω → Mass) (he : AEMeasurable e (X.law (x : ℝ)))
    (hExp : Killing.HasExponentialKilling (X.law (x : ℝ)) e q)
    (hI : IndependentKilling X e) :
    ((X.law (x : ℝ)).prod (expMeasure (q : ℝ))).map
      (fun p : Ω × ℝ => ENNReal.ofReal
        (AvramDividend.Classical.runningSup R p.2.toNNReal p.1-R.X p.2.toNNReal p.1)) =
      (X.law (x : ℝ)).map (runningSup X x e) := by sorry
