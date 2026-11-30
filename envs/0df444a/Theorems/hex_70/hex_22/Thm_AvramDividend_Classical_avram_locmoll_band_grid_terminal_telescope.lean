-- Prove2me | Theorems.hex_70.hex_22.Thm_AvramDividend_Classical_avram_locmoll_band_grid_terminal_telescope
-- name    : AvramDividend.Classical.avram_locmoll_band_grid_terminal_telescope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:37:36.715844+00:00
-- url     : https://prove2.me/theorems/70225489-b0ec-5d34-9952-1fda17c8c273
-- title:
--   Terminal correction across a clipped grid telescopes even with repeated terminal cells
-- statement:
--   Terminal correction across a clipped grid telescopes even with repeated terminal cells
-- source:
--   Exact physical dividend grid ledger b1fb1ecb-b85a-5b16-a96e-a6d7836b45a4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_grid_terminal_telescope
    (v : ℕ → ℝ≥0) (N : ℕ) (θ : ℝ≥0)
    (hv : Monotone v) (h0 : v 0 = 0) (hN : v N = θ)
    (hθ : 0 < θ) (z : ℝ) :
    (∑ i ∈ Finset.range N, if v i < v (i+1) ∧ v (i+1) = θ then z else 0) = z := by sorry
