-- Prove2me | Theorems.hex_d8.hex_78.Thm_AvramDividend_Classical_avram_a07_lsc_occupied_grid_binomial_all_activity
-- name    : AvramDividend.Classical.avram_a07_lsc_occupied_grid_binomial_all_activity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:45:57.468136+00:00
-- url     : https://prove2.me/theorems/d8787fa7-5ad8-513d-84a7-516a75f222e3
-- title:
--   Occupied physical time-grid count is binomial for arbitrary Lévy activity
-- statement:
--   The binomial law of occupied physical grid cells does not require finite total jump intensity. Independence of intrinsic counts on disjoint equal-length time cells and stationary occupancy events suffice.
-- source:
--   Generalisation of proved Avram grid binomial law and its iid indicator proof.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_occupied_grid_binomial_all_activity
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
    let Z : ℕ → Ω → ℕ := fun n ω =>
      ((Finset.range n).filter (fun i : ℕ =>
        NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
    ∃ p : ℕ → unitInterval,
      (∀ n : ℕ, (p n : ℝ) =
        1 - (P {ω : Ω | NX ω (Ioc 0 (δ n) ×ˢ B) = 0}).toReal) ∧
      ∀ n : ℕ, P.map (Z n) = Bin(n, p n) := by sorry
