-- Prove2me | Theorems.hex_79.hex_7a.Thm_LoeffenRenaud2010_Bridges_actual_cash_predecessor_path_limit
-- name    : LoeffenRenaud2010.Bridges.actual_cash_predecessor_path_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:57.292317+00:00
-- url     : https://prove2.me/theorems/797a8a29-7f72-56b8-9d9d-05e6a772a977
-- title:
--   The right-discounted cash converges to the actual strict stopped cash
-- statement:
--   Combine the vanishing mesh factor with the limit of compact Stieltjes prefixes.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_cash_predecessor_path_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x q : ℝ) (hq : 0 ≤ q) (hD : IsDividendStrategy 𝓕 D) (w : Ω)
    (s : ℝ≥0) (hs : 0 < s) (hR : (s:ℝ≥0∞) ≤ ruinTime X x D w)
    (u : ℕ → ℕ → ℝ≥0) (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, u n 0 = 0)
    (k : ℕ → ℕ) (hk : ∀ n, u n (k n) < s)
    (hK : Tendsto (fun n => (u n (k n):ℝ)) atTop (𝓝 (s:ℝ)))
    (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hd : Tendsto d atTop (𝓝 0))
    (hstep : ∀ n i, i < k n → (u n (i+1):ℝ)-(u n i:ℝ) ≤ d n) :
    Tendsto (fun n => rightLimit D 0 w+∑ i ∈ Finset.range (k n),
      Real.exp (-q*(u n (i+1):ℝ))*(rightLimit D (u n (i+1)) w-rightLimit D (u n i) w))
      atTop (𝓝 ((∫⁻ t in paymentTimes (ruinTime X x D w) ∩
        {t | t < (s:ℝ) ∨ t=0}, ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D w)).toReal)) := by
  sorry
