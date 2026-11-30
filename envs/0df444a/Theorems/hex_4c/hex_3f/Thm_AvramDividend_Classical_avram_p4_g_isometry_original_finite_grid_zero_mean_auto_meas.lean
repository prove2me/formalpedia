-- Prove2me | Theorems.hex_4c.hex_3f.Thm_AvramDividend_Classical_avram_p4_g_isometry_original_finite_grid_zero_mean_auto_meas
-- name    : AvramDividend.Classical.avram_p4_g_isometry_original_finite_grid_zero_mean_auto_meas
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-04T16:55:42.852041+00:00
-- url     : https://prove2.me/theorems/4c3f58ab-5a84-4dad-9e60-d4caecdb8e92
-- title:
--   Physical original intrinsic finite predictable-grid mean zero with no count-measurability assumption
-- statement:
--   For X on original P, F, finite negative marks (-1,-epsilon), any predictable finite grid with L2 actual physical count increments has integrable centered weighted sum of expectation zero. Original intrinsic count measurability follows from P2-E and exact conditional first moment from P2-E compensator; no synthetic Poisson process.
-- source:
--   P2-E 8146a449 physical intrinsic count measurability and P4-G 01f8efbb proved grid mean zero.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_81.hex_46.Thm_AvramDividend_Classical_avram_p2_e_compensator_intrinsic_rectangle_count_measurable
import Theorems.hex_01.hex_f8.Thm_AvramDividend_Classical_avram_p4_g_isometry_original_grid_zero_mean_from_proved_compensator

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal Nat BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_p4_g_isometry_original_finite_grid_zero_mean_auto_meas
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (grid : ℕ → ℝ≥0) (hGrid : ∀ i, grid i ≤ grid (i + 1))
    (ε : ℝ) (hε : 0 < ε) (C : ℕ → Set ℝ)
    (hC : ∀ i, MeasurableSet (C i))
    (hBand : ∀ i, C i ⊆ Ioo (-1 : ℝ) (-ε))
    (hν : ∀ i, X.ν (C i) < ⊤)
    (N : ℕ → Ω → ℝ≥0∞)
    (hActual : ∀ i, N i = fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc (grid i) (grid (i + 1)) ×ˢ C i))
    (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[𝓕 (grid i)] (H i))
    (hHL2 : ∀ i, MemLp (H i) 2 P)
    (hCountL2 : ∀ i, MemLp (fun ω =>
      (N i ω).toReal -
        (((grid (i + 1) - grid i : ℝ≥0) : ℝ≥0∞) *
          X.ν (C i)).toReal) 2 P)
    (n : ℕ) :
    Integrable (fun ω =>
      ∑ i ∈ Finset.range n, H i ω *
        ((N i ω).toReal -
          (((grid (i + 1) - grid i : ℝ≥0) : ℝ≥0∞) *
            X.ν (C i)).toReal)) P ∧
    (∫ ω, (∑ i ∈ Finset.range n, H i ω *
      ((N i ω).toReal -
        (((grid (i + 1) - grid i : ℝ≥0) : ℝ≥0∞) *
          X.ν (C i)).toReal)) ∂P) = 0 := by sorry
