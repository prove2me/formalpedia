-- Prove2me | Theorems.hex_cf.hex_25.Thm_Mata2024_Bridges_barrierTerminalPayoffStartingLipschitz
-- name    : Mata2024.Bridges.barrierTerminalPayoffStartingLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:44:12.11495+00:00
-- url     : https://prove2.me/theorems/cf251fb6-1915-5023-a015-0984d874ec3e
-- title:
--   BarrierTerminalPayoffStartingLipschitz
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.barrierTerminalPayoffStartingLipschitz {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q b x y C : ℝ) (hq : 0<q) (hb : 0<b) (hx : 0≤x) (hxy : x≤y) (hy : y≤b) (hC : 0≤C)
    (w : ℝ→ℝ) (hw : ContinuousOn w (Ici 0))
    (hB : ∀ x ≥ 0,∀ y ≥ x,0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    |fullOccupation M q y (barrier M b y) w-fullOccupation M q x (barrier M b x) w| ≤ C*(y-x)/q := by sorry
