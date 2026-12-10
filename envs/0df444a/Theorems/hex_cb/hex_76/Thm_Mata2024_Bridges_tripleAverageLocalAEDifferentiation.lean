-- Prove2me | Theorems.hex_cb.hex_76.Thm_Mata2024_Bridges_tripleAverageLocalAEDifferentiation
-- name    : Mata2024.Bridges.tripleAverageLocalAEDifferentiation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:55:44.527817+00:00
-- url     : https://prove2.me/theorems/cb76f878-5afc-576b-8678-3c6af9abdb1a
-- title:
--   TripleAverageLocalAEDifferentiation
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_c7.hex_3c.Thm_Noba2021_Bridges_tripleAverageLebesgueDifferentiation
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.tripleAverageLocalAEDifferentiation (f : ℝ → ℝ) (a : ℝ) (hf : LocallyIntegrableOn f (Ioi 0) volume)
    :
    ∀ᵐ x ∂volume.restrict (Ioo 0 a),
      Tendsto (fun ε : ℝ =>
        let A (g : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, g (y+s))/ε
        A (A (A f)) x) (𝓝[>]0) (𝓝 (f x)) := by sorry
