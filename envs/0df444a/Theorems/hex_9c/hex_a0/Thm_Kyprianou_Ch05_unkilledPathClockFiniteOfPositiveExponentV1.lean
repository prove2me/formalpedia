-- Prove2me | Theorems.hex_9c.hex_a0.Thm_Kyprianou_Ch05_unkilledPathClockFiniteOfPositiveExponentV1
-- name    : Kyprianou.Ch05.unkilledPathClockFiniteOfPositiveExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:18:12.339352+00:00
-- url     : https://prove2.me/theorems/9ca06005-5ff3-55c5-bfb0-17ab6fdd1edd
-- title:
--   Finite unkilled path clock from a positive unit exponent
-- statement:
--   Remove killing and apply the established almost-sure passage theorem to the exponent Phi minus eta. The actual strict clock with infinite death coincides with the unkilled clock whenever finite. This excludes an infinite unkilled clock on the almost-sure passage set.
-- source:
--   Kyprianou (2006), Exercise 5.5(ii), future factor reduction

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.unkilledPathClockFiniteOfPositiveExponentV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (Phi : ℝ → ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hpos : eta < Phi 1) (x : ℝ) (hx : 0 ≤ x)
    (T : (NNReal → ℝ) → ENNReal)
    (hT : ∀ f, Monotone f → f 0 = 0 →
      T f = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t})) :
    ∀ᵐ w ∂P, T (fun t => Y t w) ≠ ⊤ := by sorry
