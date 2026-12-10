-- Prove2me | Theorems.hex_93.hex_bf.Thm_Mata2024_Bridges_flatPastForPositiveDrawdownAE
-- name    : Mata2024.Bridges.flatPastForPositiveDrawdownAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:20:35.976362+00:00
-- url     : https://prove2.me/theorems/93bf23f3-d2be-5989-a003-9e5739a9c759
-- title:
--   Flat Past For Positive Drawdown AE
-- statement:
--   Flat Past For Positive Drawdown AE. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.flatPastForPositiveDrawdownAE (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h₀ : X 0=0) :
    let S (t : ℝ) := LevyExtrema.SBA.runSup X t.toNNReal
    ∀ᵐ t : ℝ ∂volume.restrict (Ici (0:ℝ)), X t.toNNReal < S t → 0 < t →
      ∃ q : ℚ, max (q:ℝ) 0 < t ∧ S (max (q:ℝ) 0) = S t := by sorry
