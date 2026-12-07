-- Prove2me | Theorems.hex_bf.hex_ab.Thm_Kyprianou_Ch10_LampertiRepair_original_driver_raw_laplace_from_independent_killing
-- name    : Kyprianou.Ch10.LampertiRepair.original_driver_raw_laplace_from_independent_killing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:07:35.914467+00:00
-- url     : https://prove2.me/theorems/bfab63ee-faf2-5606-add0-a5f1656cba86
-- title:
--   Independent exponential killing separates from the original raw Laplace exponent
-- statement:
--   Factor the positive survival probability from the true killed transform; the resulting raw exponent is the same mechanism plus its killing rate.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.original_driver_raw_laplace_from_independent_killing {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (kill : Ω → Mass) (T : Mechanism.Parameters) (x : ℝ)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T) :
    ∀ t q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * (X.path t w - x)))) ∂X.law x) =
        ENNReal.ofReal (Real.exp ((t : ℝ) * (Mechanism.psi T q + (T.killing : ℝ)))) := by sorry
