-- Prove2me | Theorems.hex_bf.hex_3b.Thm_Kyprianou_Ch05_killedLaplaceExponentDriftLowerBoundV1
-- name    : Kyprianou.Ch05.killedLaplaceExponentDriftLowerBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:46:30.24112+00:00
-- url     : https://prove2.me/theorems/bf3b95e7-b3b9-4a37-9488-6433a7ad1941
-- title:
--   killedLaplaceExponentDriftLowerBoundV1
-- statement:
--   The Lévy integral is nonnegative for a nonnegative Laplace argument and positive jump sizes. The killing and drift terms therefore form a lower bound for the exponent.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedLaplaceExponentDriftLowerBoundV1
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (theta : ℝ) (htheta : 0 ≤ theta) :
    eta+d*theta ≤ Phi theta := by sorry
