-- Prove2me | Theorems.hex_ab.hex_fc.Thm_Kyprianou_Ch10_Grey_positive_cumulant_ratio_exponential
-- name    : Kyprianou.Ch10.Grey.positive_cumulant_ratio_exponential
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:54:20.494499+00:00
-- url     : https://prove2.me/theorems/abfc99f6-8f48-5fa8-bb96-dbdaffd4c3b9
-- title:
--   The ratio of positive mechanism values is the exponential of a flow integral
-- statement:
--   Differentiate the logarithm of the mechanism along the branching flow and integrate its derivative over physical time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.positive_cumulant_ratio_exponential (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (D : ℝ → ℝ)
    (hDc : ContinuousOn D (Ioi 0))
    (hD : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun a : ℝ => Mechanism.psi T a.toNNReal) (D r) r)
    (hψp : ∀ r : ℝ, 0 < r → 0 < Mechanism.psi T r.toNNReal)
    (θ : Time) (hθ : 0 < θ) (t : ℝ) (ht : 0 ≤ t)
    (hup : ∀ s : ℝ, 0 ≤ s → 0 < u s θ) :
    Mechanism.psi T (u t θ).toNNReal / Mechanism.psi T θ =
      Real.exp (-(∫ s in (0 : ℝ)..t, D (u s θ))) := by sorry
