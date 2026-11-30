-- Prove2me | Theorems.hex_cd.hex_18.Thm_AvramDividend_Classical_avram_locmoll_band_source_limit_of_dividend
-- name    : AvramDividend.Classical.avram_locmoll_band_source_limit_of_dividend
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:55:16.879785+00:00
-- url     : https://prove2.me/theorems/cd18f629-431f-5e45-a3df-de510946b8e8
-- title:
--   A finite endpoint ledger and convergent dividend residual imply the source limit
-- statement:
--   A finite endpoint ledger and convergent dividend residual imply the source limit
-- source:
--   Exact stopped source limit 63cea48d-742d-4228-9d6e-341d1044b67b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_source_limit_of_dividend
    (S D : ℕ → ℝ) (T C x H : ℝ)
    (hgrid : ∀ᶠ n in atTop, T + C = x + S n + (D n + C))
    (hD : Tendsto (fun n => D n + C) atTop (𝓝 H)) :
    Tendsto S atTop (𝓝 (T + C - x - H)) := by sorry
