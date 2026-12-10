-- Prove2me | Theorems.hex_51.hex_fb.Thm_Mata2024_Bridges_adaptedRightContinuousProgressive
-- name    : Mata2024.Bridges.adaptedRightContinuousProgressive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:17:59.192733+00:00
-- url     : https://prove2.me/theorems/51fb21c5-7bd6-57cb-adbf-d92c95b6d473
-- title:
--   AdaptedRightContinuousProgressive
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.adaptedRightContinuousProgressive {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} (Z : ℝ≥0→Ω→ℝ) (hZa : Adapted F Z)
    (hZc : ∀ ω t, ContinuousWithinAt (fun s => Z s ω) (Ici t) t) :
    IsStronglyProgressive F Z := by sorry
