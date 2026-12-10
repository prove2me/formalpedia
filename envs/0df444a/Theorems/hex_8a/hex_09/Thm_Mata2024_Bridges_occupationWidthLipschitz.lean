-- Prove2me | Theorems.hex_8a.hex_09.Thm_Mata2024_Bridges_occupationWidthLipschitz
-- name    : Mata2024.Bridges.occupationWidthLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:15:39.228437+00:00
-- url     : https://prove2.me/theorems/8a09315e-6b40-5399-a888-8ceb443f83e5
-- title:
--   Barrier width bound for discounted terminal occupation
-- statement:
--   Couple the reserves at two widths and apply the payoff chord bound before expectation. The discounted occupation difference is at most the width difference times the payoff Lipschitz bound divided by the discount rate.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.occupationWidthLipschitz {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (θ x a b L : ℝ) (hθ : 0 < θ) (ha : Eligible M a) (hab : a < b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0))
    (hL : ∀ u ≥ 0, ∀ v ≥ u, |w v-w u| ≤ L*(v-u)) (hL0 : 0 ≤ L) :
    |fullOccupation M θ x (barrier M b x) w - fullOccupation M θ x (barrier M a x) w|
      ≤ L*(b-a)/θ := by sorry
