-- Prove2me | Theorems.hex_cc.hex_fd.Thm_AvramDividend_Classical_avram_p4_s3_interval_e_original_physical_grid_isometry_l2_integrability_auto
-- name    : AvramDividend.Classical.avram_p4_s3_interval_e_original_physical_grid_isometry_l2_integrability_auto
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-05T12:48:28.682597+00:00
-- url     : https://prove2.me/theorems/ccfd7ded-2cf1-4ea0-8b95-e7c2f95d4f16
-- title:
--   Original physical bounded predictable grid isometry with source L2 count integrability automatic
-- statement:
--   For an actual physical marked negative-jump finite predictable grid of a spectrally negative Levy process, with bounded adapted L² coefficients and the genuine cell conditional count-variance identity, the compensated grid sum has exact L² isometry. This adapter proves the additional source count L² and bounded weight L∞ hypotheses from the true original full-band count second moment and physical uniform bound. The theorem leaves the substantive hSecond and predictable-prefix filtration hypotheses explicit, reducing the invocation burden in P4-F3 without stochastic axioms.
-- source:
--   Composes public Proved 01268a25 (original physical finite-grid isometry with complete integrability) and 963870c8 (genuine original centred-count L² from full-band moments). MemLp.of_bound discharges H∞ with authentic source H∈L² and |H|≤L. Applied directly to source N and ν, no law substitution.

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_p4_s3_interval_e_original_physical_grid_isometry_l2_integrability_auto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (cut : ℕ)
    (grid : ℕ → ℝ≥0) (hGrid : ∀ i, grid i ≤ grid (i + 1))
    (hTime : ∀ i, grid i ≤ T)
    (ε : ℝ) (hε : 0 < ε) (B : ℕ → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hBand : ∀ i, B i ⊆ Ioo (-1 : ℝ) (-ε))
    (hCut : ∀ i, B i ⊆ Iic (-(1 / ((cut : ℝ) + 1))))
    (hν : ∀ i, X.ν (B i) < ⊤)
    (N : ℕ → Ω → ℝ≥0∞)
    (hActual : ∀ i, N i = fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc (grid i) (grid (i + 1)) ×ˢ B i))
    (r : ℕ → ℝ)
    (hRate : ∀ i, r i =
      (((grid (i + 1) - grid i : ℝ≥0) : ℝ≥0∞) * X.ν (B i)).toReal)
    (H D : ℕ → Ω → ℝ)
    (hD : ∀ i ω, D i ω = H i ω * ((N i ω).toReal - r i))
    (hH : ∀ i, StronglyMeasurable[𝓕 (grid i)] (H i))
    (hHL2 : ∀ i, MemLp (H i) 2 P)
    (L : ℝ) (hBound : ∀ i ω, |H i ω| ≤ L)
    (hPrefix : ∀ i, StronglyMeasurable[𝓕 (grid i)]
      (fun ω => ∑ j ∈ Finset.range i, D j ω))
    (hSecond : ∀ i, P[(fun ω => ((N i ω).toReal - r i) ^ 2)
      | 𝓕 (grid i)] =ᵐ[P] (fun _ => r i))
    (n : ℕ) :
    (∫ ω, (∑ i ∈ Finset.range n, D i ω) ^ 2 ∂P) =
      ∑ i ∈ Finset.range n, r i * ∫ ω, (H i ω) ^ 2 ∂P := by sorry
