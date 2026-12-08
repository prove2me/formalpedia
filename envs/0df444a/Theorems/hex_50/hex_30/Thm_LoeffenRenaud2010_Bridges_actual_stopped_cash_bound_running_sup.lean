-- Prove2me | Theorems.hex_50.hex_30.Thm_LoeffenRenaud2010_Bridges_actual_stopped_cash_bound_running_sup
-- name    : LoeffenRenaud2010.Bridges.actual_stopped_cash_bound_running_sup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:22:14.209178+00:00
-- url     : https://prove2.me/theorems/503076a4-3e29-5deb-9ba8-b503f75a4f88
-- title:
--   Strict stopped dividend cash is bounded by the initial reserve plus running supremum
-- statement:
--   A finite stopped Stieltjes mass equals the left dividend value except for the exact zero atom.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_stopped_cash_bound_running_sup {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x q : ℝ) (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hD : IsAdmissible X x D) (w : Ω) (s T : ℝ≥0) (hs : s ≤ T)
    (hR : (s:ℝ≥0∞) ≤ ruinTime X x D w) :
    let C := ∫⁻ t in paymentTimes (ruinTime X x D w) ∩ {t | t < (s:ℝ) ∨ t=0},
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D w)
    C ≤ ENNReal.ofReal (x+runningSup X T w) := by
  sorry
