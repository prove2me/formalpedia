-- Prove2me | Theorems.hex_ba.hex_03.Thm_Kyprianou_Ch05_killedSubordinatorFixedTimeZeroPositiveDriftV1
-- name    : Kyprianou.Ch05.killedSubordinatorFixedTimeZeroPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:48:39.569293+00:00
-- url     : https://prove2.me/theorems/ba037182-93b6-4ab4-ab04-daeedfd6a9fc
-- title:
--   killedSubordinatorFixedTimeZeroPositiveDriftV1
-- statement:
--   Positive drift bounds the Laplace transform of a positive-time marginal by a geometric sequence with ratio below one. Thus the marginal has no zero atom.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedSubordinatorFixedTimeZeroPositiveDriftV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hd : 0 < d) (t : NNReal) (ht : 0 < t) :
    P {w | Y t w = 0} = 0 := by sorry
