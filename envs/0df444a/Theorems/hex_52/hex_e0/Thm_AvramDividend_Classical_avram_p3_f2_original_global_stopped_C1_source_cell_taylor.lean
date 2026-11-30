-- Prove2me | Theorems.hex_52.hex_e0.Thm_AvramDividend_Classical_avram_p3_f2_original_global_stopped_C1_source_cell_taylor
-- name    : AvramDividend.Classical.avram_p3_f2_original_global_stopped_C1_source_cell_taylor
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-04T19:02:05.779196+00:00
-- url     : https://prove2.me/theorems/52e00f5f-864c-4349-a787-5d540198ee48
-- title:
--   Global original stopped physical-mesh C1 Taylor bound with one shared delta
-- statement:
--   The original controlled source mesh has a globally uniform derivative modulus across all sample paths and physical grids in one compact positive reserve band. The source-exact C1 Taylor lemma then yields the literal mesh increment remainder bound with a single delta chosen independently of the sample path and grid. All source paths and control processes retain their exact original definitions; inclusion in a compact positive interior band and small increments remain explicit hypotheses, and endpoint atoms are deferred to stopping reconciliation.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_4b.hex_3f.Thm_AvramDividend_Classical_avram_p3_f2_original_global_positive_cap_C1_source_mesh_modulus
import Theorems.hex_dc.hex_77.Thm_AvramDividend_Classical_avram_p3_f2_original_stopped_interior_C1_source_cell_taylor
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_p3_f2_original_global_stopped_C1_source_cell_taylor
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (C : ℝ≥0∞)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (w : ℝ → ℝ)
    (hwC1 : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hOpen : IsOpen {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (a b : ℝ)
    (hBand : Set.Icc a b ⊆
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) :
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
      ∀ (ω : Ω) (u : ℕ → ℝ≥0) (n : ℕ),
        let J : ℝ≥0 → ℝ := fun t =>
          ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
            Function.leftLim (fun r : ℝ≥0 => X.X r ω) v - X.X v ω else 0
        let Y : ℝ≥0 → ℝ := fun t => X.X t ω + J t
        let z : ℕ → ℝ := fun i =>
          x + X.X (u i) ω - rightLimit D (u i) ω
        let c : ℕ → ℝ := fun i => Y (u (i + 1)) - Y (u i)
        (∀ i, i < n →
          Set.uIcc (z i) (z i + c i) ⊆ Set.Icc a b) →
        (∀ i, i < n → |c i| < δ) →
        ∀ i, i < n →
          |w (z i + c i) - w (z i) - deriv w (z i) * c i| ≤
            ε * |c i| := by sorry
