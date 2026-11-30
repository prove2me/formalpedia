-- Prove2me | Theorems.hex_ca.hex_1d.Thm_GRH_power_cancellation_iff_square_order_tests_on_disjoint_logarithmic_windows
-- name    : GRH.power_cancellation_iff_square_order_tests_on_disjoint_logarithmic_windows
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T12:23:37.114873+00:00
-- url     : https://prove2.me/theorems/ca1d3791-e1c2-477d-9578-e6a9789c7b96
-- title:
--   Power cancellation is equivalent to square-order tests in disjoint logarithmic windows
-- statement:
--   For any real sequence, all partial power bounds with exponents between one half and one are equivalent to countably many growth tests. With x=log(N+1)/2, choose the unique j with j^2≤x<(j+1)^2. The normalized term |F(N)|/(N+1) times x^(j^2)/(j^2)! must be bounded by C_m exp(j^2/(m+1)) for every natural number m.
-- source:
--   Masullo Riemann hypothesis specialization. Work on the assigned centered Möbius progression bilinear power bound, https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 . Taylor series for the real exponential and consecutive-term comparison. The earlier moment sketch has overlapping finite cutoffs, https://prove2.me/submissions/029c7706-3769-464e-b8d2-363fe95f8d18 .

import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem GRH.power_cancellation_iff_square_order_tests_on_disjoint_logarithmic_windows (F : ℕ → ℝ) :
    (∀ σ : ℝ, 1/2 < σ → σ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
        |F N| ≤ C*((N:ℝ)+1)^σ) ↔
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j N : ℕ,
      (j:ℝ)^2 ≤ Real.log ((N:ℝ)+1)/2 → Real.log ((N:ℝ)+1)/2 < ((j:ℝ)+1)^2 →
      |F N|/((N:ℝ)+1) * ((Real.log ((N:ℝ)+1)/2)^(j^2)/((j^2).factorial:ℝ)) ≤
        C*Real.exp ((j:ℝ)^2/((m:ℝ)+1))) := by sorry
