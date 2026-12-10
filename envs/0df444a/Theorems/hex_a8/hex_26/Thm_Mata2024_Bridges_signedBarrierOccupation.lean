-- Prove2me | Theorems.hex_a8.hex_26.Thm_Mata2024_Bridges_signedBarrierOccupation
-- name    : Mata2024.Bridges.signedBarrierOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:49:42.051379+00:00
-- url     : https://prove2.me/theorems/a82613e0-3c1b-5d80-9a60-fbaab16e436d
-- title:
--   Signed discounted occupation of a double-reflected reserve
-- statement:
--   For any eligible barrier and continuous payoff on the half-line, the real discounted occupation equals the difference of the expected positive and negative discounted payoff integrals.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.signedBarrierOccupation {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a b x : ℝ) (ha : 0 < a) (hb : Eligible M b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Ici 0)) :
    terminalReward M a x (barrier M b x) w =
      (fullOccupation M a x (barrier M b x) w : EReal) := by sorry
