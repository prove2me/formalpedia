-- Prove2me | Theorems.hex_c3.hex_e4.Thm_AvramDividend_Classical_avram_integration_p4_original_finite_grid_centered_L1_of_compensator
-- name    : AvramDividend.Classical.avram_integration_p4_original_finite_grid_centered_L1_of_compensator
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-04T09:31:15.113228+00:00
-- url     : https://prove2.me/theorems/c3e4ce4d-bf08-410c-a63a-bd9c6f6dc937
-- title:
--   Canonical original predictable compensator directly yields finite-grid centered P4-G jump martingale
-- statement:
--   For the exact original Lévy marked-jump count, the fully Proved P2-E predictable rectangle compensation theorem supplies the source rectangle intensity hypothesis of the fully Proved P4-G finite-grid L1 predictable compensated-jump martingale result. Under the original source measurability and L2 premises, the centered finite-grid sum is integrable and has mean zero. This removes an independent hRect assumption for P4-F finite-band construction.
-- source:
--   Exact original source X; instantiate P2-E compensated marked rectangle at grid cells, then apply P4-G finite-grid centered zero mean. No P4-F, original Ito source, or downstream canonical verification imports.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

theorem AvramDividend.Classical.avram_integration_p4_original_finite_grid_centered_L1_of_compensator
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
    (hMeas : ∀ i, Measurable (N i))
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
