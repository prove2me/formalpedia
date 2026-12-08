-- Prove2me | Theorems.hex_64.hex_2a.Thm_LoeffenRenaud2010_Bridges_actual_affine_strategy_from_finite_horizon_bound
-- name    : LoeffenRenaud2010.Bridges.actual_affine_strategy_from_finite_horizon_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:51:24.825758+00:00
-- url     : https://prove2.me/theorems/642a5d15-5c31-5373-b384-99b0365f7e2f
-- title:
--   Strict finite-horizon signed cash budgets imply the original affine strategy bound
-- statement:
--   Use the exact original stopped cash exhaustion and integrable signed terminal surrogate limit.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_affine_strategy_from_finite_horizon_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hq : 0 < q) (hx : 0 ≤ x)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D) (v : ℝ)
    (hZ : Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P)
    (hBudget : ∀ n : ℕ,
      ((∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (((n+1 : ℕ) : ℝ)),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω) ∂P) : EReal) +
      (fun r : ℝ => (r : EReal))
        ((∫ ω, ({w | ruinTime X x D w ≤ ((n+1 : ℕ) : ℝ≥0∞)} : Set Ω).indicator
            (LoeffenRenaud2010.discountedTerminal X q x S K D) ω ∂P) -
          |S| * Real.exp (-(q*((n+1 : ℕ):ℝ)))) ≤ (v : EReal)) :
    LoeffenRenaud2010.strategyValue X q x S K D ≤ (v : EReal) := by
  sorry
