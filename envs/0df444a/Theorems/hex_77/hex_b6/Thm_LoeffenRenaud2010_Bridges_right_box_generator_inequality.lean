-- Prove2me | Theorems.hex_77.hex_b6.Thm_LoeffenRenaud2010_Bridges_right_box_generator_inequality
-- name    : LoeffenRenaud2010.Bridges.right_box_generator_inequality
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:57:45.256279+00:00
-- url     : https://prove2.me/theorems/77b6d2e2-6391-5245-9105-807b60f050de
-- title:
--   Averaging preserves the linear generator and dividend inequalities
-- statement:
--   Integrate the real-valued HJB inequality with positive normalisation and use the linearity of the drift, jump and Gaussian terms.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_box_generator_inequality (v g d j : ℝ → ℝ) (σ c q e x : ℝ) (he : 0 < e)
    (hv : IntervalIntegrable v volume (x+e) (x+2*e))
    (hg : IntervalIntegrable g volume (x+e) (x+2*e))
    (hd : IntervalIntegrable d volume (x+e) (x+2*e))
    (hj : IntervalIntegrable j volume (x+e) (x+2*e))
    (hH : ∀ t ∈ Icc (x+e) (x+2*e), σ^2/2*d t+c*g t+j t ≤ q*v t)
    (hG : ∀ t ∈ Icc (x+e) (x+2*e), 1 ≤ g t) :
    1 ≤ (∫ t in (x+e)..(x+2*e), g t)/e ∧
    σ^2/2*((∫ t in (x+e)..(x+2*e), d t)/e) +
        c*((∫ t in (x+e)..(x+2*e), g t)/e) +
        ((∫ t in (x+e)..(x+2*e), j t)/e) ≤
          q*((∫ t in (x+e)..(x+2*e), v t)/e) := by
  sorry
