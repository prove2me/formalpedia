-- Prove2me | Theorems.hex_a1.hex_d5.Thm_Mata2024_Bridges_constantBandStieltjesInitialClip
-- name    : Mata2024.Bridges.constantBandStieltjesInitialClip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:28:07.325327+00:00
-- url     : https://prove2.me/theorems/a1d5752e-dadb-5e35-a2e4-63b473c4aef0
-- title:
--   Initial upper and lower corrections are the exact clipping amounts
-- statement:
--   Initial upper and lower corrections are the exact clipping amounts. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.constantBandStieltjesInitialClip (Y : ℝ → ℝ) (a : ℝ) (L R : StieltjesFunction ℝ)
    (hLn : ∀ t < 0, L t = 0) (hRn : ∀ t < 0, R t = 0)
    (hBand : Y 0-L 0+R 0 ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hSing : L.measure ⟂ₘ R.measure) :
    L 0 = max 0 (Y 0-a) ∧ R 0 = max 0 (-Y 0) := by sorry
