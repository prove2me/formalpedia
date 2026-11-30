-- Prove2me | Theorems.hex_64.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_uniform_left_quadrature
-- name    : AvramDividend.Classical.avram_locmoll_uniform_left_quadrature
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:09:27.060841+00:00
-- url     : https://prove2.me/theorems/64cd6174-ae6b-40cb-ac44-619b259787f4
-- title:
--   Uniform strictly left-sided quadrature of bounded stopped càdlàg coefficients
-- statement:
--   A bounded continuous function of time and a path with left limits has stopped uniform quadrature converging to its left-limit time integral, with a uniform bound.
-- source:
--   3af982c9-b072-5ed2-bfdf-7ce55c7e8b5a

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_uniform_left_quadrature
    (T θ : ℝ≥0) (hθ : θ ≤ T) (Y : ℝ≥0 → ℝ)
    (hY : ∀ t : ℝ≥0, 0 < t → Tendsto Y (𝓝[<] t) (𝓝 (Function.leftLim Y t)))
    (F : ℝ≥0 → ℝ → ℝ) (hF : Continuous (fun p : ℝ≥0 × ℝ => F p.1 p.2))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ s < θ, |F s (Y s)| ≤ B) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T/((n : ℝ≥0)+1)
    let c : ℕ → ℕ → ℝ := fun n i => if u n i < θ then F (u n i) (Y (u n i)) else 0
    let Q : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n+1), ((T : ℝ)/((n : ℝ)+1))*c n i
    (∀ n, |Q n| ≤ (T : ℝ)*B) ∧
      Tendsto Q atTop (𝓝 (∫ t in Ioc (0 : ℝ) (θ : ℝ),
        F t.toNNReal (Function.leftLim Y t.toNNReal))) := by sorry
