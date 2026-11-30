-- Prove2me | Theorems.hex_68.hex_55.Thm_Kyprianou_Ch05_killedPassageWeightedPayoffUnkilledClockV1
-- name    : Kyprianou.Ch05.killedPassageWeightedPayoffUnkilledClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:20:28.13382+00:00
-- url     : https://prove2.me/theorems/6855897d-1837-45e0-90d6-d9561fc46c85
-- title:
--   Remove independent killing from the weighted stopped payoff
-- statement:
--   For an almost surely finite unkilled path clock, use the measurable universal right evaluation to represent the weighted payoff at the elapsed clock. Apply independent killing survival to the measurable shifted clock, pull the path-law integral back to the original space, and combine the time discount with the survival exponential.
-- source:
--   Kyprianou (2006), Exercise 5.5(ii), future factor reduction

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedPassageWeightedPayoffUnkilledClockV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (x alpha beta : ℝ) (T : (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ f, Monotone f → f 0 = 0 →
      T f = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (hfin : ∀ᵐ w ∂P, T (fun t => Y t w) ≠ ⊤) (s : NNReal) :
    let r := fun w => (T (fun t => Y t w)).toNNReal
    (∫⁻ w, ENNReal.ofReal (if PassageFinite Y death x w ∧
        ((passageFiniteTime Y death x w + s : NNReal) : WithTop NNReal) < death w
      then Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : ℝ)
        - beta * Y (passageFiniteTime Y death x w+s) w) else 0) ∂P) =
    ∫⁻ w, ENNReal.ofReal (Real.exp (-(alpha+eta)*((r w+s : NNReal) : ℝ)
      - beta * Y (r w+s) w)) ∂P := by sorry
