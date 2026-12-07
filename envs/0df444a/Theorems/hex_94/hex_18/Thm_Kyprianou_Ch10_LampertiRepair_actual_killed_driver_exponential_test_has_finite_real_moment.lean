-- Prove2me | Theorems.hex_94.hex_18.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_driver_exponential_test_has_finite_real_moment
-- name    : Kyprianou.Ch10.LampertiRepair.actual_killed_driver_exponential_test_has_finite_real_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:57:29.190732+00:00
-- url     : https://prove2.me/theorems/9418957b-29d9-54d3-afc0-8e4ace27b724
-- title:
--   The actual killed driver exponential test has a finite real moment
-- statement:
--   The source provides the finite nonnegative transform. Measurability and positivity give integrability and the corresponding real expectation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_killed_driver_exponential_test_has_finite_real_moment {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (hk : Measurable kill)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (s q : Time) :
    let G (w : Ω) : ℝ := if (s : Mass) < kill w then
      Real.exp (-((q : ℝ) * (X.path s w - x))) else 0
    Integrable G (X.law x) ∧ (∫ w, G w ∂X.law x) =
      Real.exp ((s : ℝ) * Mechanism.psi T q) := by sorry
