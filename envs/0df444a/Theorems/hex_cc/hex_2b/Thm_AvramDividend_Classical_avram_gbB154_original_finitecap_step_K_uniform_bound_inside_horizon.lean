-- Prove2me | Theorems.hex_cc.hex_2b.Thm_AvramDividend_Classical_avram_gbB154_original_finitecap_step_K_uniform_bound_inside_horizon
-- name    : AvramDividend.Classical.avram_gbB154_original_finitecap_step_K_uniform_bound_inside_horizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-12T12:20:06.932635+00:00
-- url     : https://prove2.me/theorems/cc2b798f-f7f8-4550-8cc7-d68998bd9fed
-- title:
--   Original finite cap K bound uniform over mesh sizes inside the time horizon
-- statement:
--   Proved B60 bounds original sampled clipped coefficients, and Proved B146 selects one mesh coefficient at physical times inside the horizon.
-- source:
--   Proved B64 and gb99 finite step bound.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_2a.hex_55.Thm_AvramDividend_Classical_avram_gbB60_finitecap_clipped_gradient_uniform_bound
import Theorems.hex_3c.hex_d4.Thm_AvramDividend_Classical_avram_gbB146_uniform_real_mesh_sum_bound_on_cells
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology
noncomputable section

theorem AvramDividend.Classical.avram_gbB154_original_finitecap_step_K_uniform_bound_inside_horizon
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ)
    (C : ℝ≥0∞) (hC : 0 < C) (hFiniteCap : C ≠ ⊤)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ρ : Ω → ℝ≥0)
    (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
      let G : ℕ → ℕ → Ω → ℝ := fun m i ω =>
        let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
        let s : ℝ≥0 := (i : ℝ≥0) * Δ
        let a : ℝ := δ / 2
        let b : ℝ := C.toReal *
          (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
        let Y : ℝ := x + X.X s ω - rightLimit D s ω
        if s < ρ ω then Real.exp (-(q * (s : ℝ))) *
          (if Y ∈ Icc a b then deriv w Y else 1)
        else 0
    let K : ℕ → ℝ → Ω → ℝ := fun m t ω =>
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
      let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
      (Finset.range (m + 1)).sum (fun i =>
        if (s i : ℝ) ≤ t ∧ t < ((s i + Δ : ℝ≥0) : ℝ)
        then G m i ω else 0)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ) (t : ℝ) (ω : Ω), t ∈ Ioo (0 : ℝ) (n : ℝ) → |K m t ω| ≤ B := by sorry
