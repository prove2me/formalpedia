-- Prove2me | Theorems.hex_91.hex_40.Thm_Kyprianou_Ch10_LampertiRepair_mean_extension_preserves_exact_compensation_for_both_endpoint_types
-- name    : Kyprianou.Ch10.LampertiRepair.mean_extension_preserves_exact_compensation_for_both_endpoint_types
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:21:24.702403+00:00
-- url     : https://prove2.me/theorems/91401650-6ca6-5b3a-8cfd-63c4b5d396c5
-- title:
--   The normalized compensation is preserved by mean continuation at zero and by retaining the cemetery
-- statement:
--   The zero endpoint uses the exponential mean correction. Killing already sets the integrand to zero, so no continuation is introduced.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.mean_extension_preserves_exact_compensation_for_both_endpoint_types (H : ℝ → ℝ) (ψ a : ℝ) (L : ℝ≥0∞) (zeroEnd : Bool)
    (hH : ∀ s t, IntervalIntegrable H volume s t) (ha : 0 ≤ a)
    (hfreeze : L ≠ ⊤ → ∀ t ≥ L.toReal, H t = if zeroEnd then 1 else 0) :
    let G := fun t : ℝ => if L ≠ ⊤ ∧ zeroEnd = true ∧ L.toReal < t
      then Real.exp (ψ * (t - L.toReal)) else H t
    G a - ψ * (∫ s in (0:ℝ)..a, G s) =
      H a - ψ * (∫ s in (0:ℝ)..(min (ENNReal.ofReal a) L).toReal, H s) := by sorry
