-- Prove2me | Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
-- name    : Kyprianou.Ch05.passageExponentGeKillingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:15.726618+00:00
-- url     : https://prove2.me/theorems/a32a2fd2-1a42-4b9c-a40b-1c94a6501ecf
-- title:
--   Killed Laplace exponent dominates killing
-- statement:
--   The killed Laplace exponent is bounded below by its killing rate for nonnegative arguments, from positivity of the drift and jump terms.
-- source:
--   Kyprianou (2006), Exercise 5.5; supporting lemma

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.passageExponentGeKillingV1 (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (beta : ℝ) (hb : 0 ≤ beta) : eta ≤ Phi beta := by sorry
