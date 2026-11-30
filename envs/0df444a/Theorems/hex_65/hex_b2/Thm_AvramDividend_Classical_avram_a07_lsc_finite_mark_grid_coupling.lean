-- Prove2me | Theorems.hex_65.hex_b2.Thm_AvramDividend_Classical_avram_a07_lsc_finite_mark_grid_coupling
-- name    : AvramDividend.Classical.avram_a07_lsc_finite_mark_grid_coupling
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:00:33.73958+00:00
-- url     : https://prove2.me/theorems/65b26543-258e-509c-992b-e671a5c4b175
-- title:
--   Finite-intensity intrinsic mark count converges in probability from occupied time grids
-- statement:
--   An intrinsic finite-intensity negative-mark count is the probability limit of its occupied-grid count when source collision probabilities have a quadratic bound in the cell duration. Finite support follows from the actual count mean, and stationary count laws transport the bound to every cell. No finite-total-intensity assumption is needed.
-- source:
--   Original physical marked count coupling, source stationary increments and quadratic collision estimates.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_finite_mark_grid_coupling
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (L : ℝ)
    (hCollision : ∀ t : ℝ≥0,
      (P {ω | (2 : ℝ) ≤
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
          (Ioc 0 t ×ˢ B)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2)
    (K : Ω → ℕ) (hK : Measurable K)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)).toReal) :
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
    Tendsto (fun n : ℕ => (P {ω : Ω | K ω ≠ Z n ω}).toReal)
      atTop (𝓝 (0 : ℝ)) := by sorry
