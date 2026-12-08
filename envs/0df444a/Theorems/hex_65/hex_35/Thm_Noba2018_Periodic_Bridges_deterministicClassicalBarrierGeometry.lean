-- Prove2me | Theorems.hex_65.hex_35.Thm_Noba2018_Periodic_Bridges_deterministicClassicalBarrierGeometry
-- name    : Noba2018.Periodic.Bridges.deterministicClassicalBarrierGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:12:50.77858+00:00
-- url     : https://prove2.me/theorems/65354e6b-2c05-5c14-a914-875391022b36
-- title:
--   Classical zero barrier on a deterministic drift path
-- statement:
--   The running supremum is the drift, and the zero-barrier strategy pays initial surplus and all positive drift without ruin.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.deterministicClassicalBarrierGeometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (w : Ω) (hc : 0 ≤ L.c) (hp : ∀ t : ℝ≥0, L.X t w = L.c * (t : ℝ)) :
    (∀ t : ℝ≥0, runningSup L t w = L.c * (t : ℝ)) ∧
    ∀ x ≥ 0, (∀ t > 0, barrierStrategy L x 0 t w = x + L.c * (t : ℝ)) ∧
      ruinTime L x (barrierStrategy L x 0) w = ⊤ := by sorry
