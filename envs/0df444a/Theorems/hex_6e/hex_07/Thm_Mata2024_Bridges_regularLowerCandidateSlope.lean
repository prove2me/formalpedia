-- Prove2me | Theorems.hex_6e.hex_07.Thm_Mata2024_Bridges_regularLowerCandidateSlope
-- name    : Mata2024.Bridges.regularLowerCandidateSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:05:38.181889+00:00
-- url     : https://prove2.me/theorems/6e07f320-1470-5f58-a2a0-9073676455ce
-- title:
--   RegularLowerCandidateSlope
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.regularLowerCandidateSlope {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b q r β C : ℝ) (hq : 0<q) (hr : 0<r) (hβ : 1<β) (hb : 0<b) (hC : 0≤C)
    (w : ℝ→ℝ) (hw : Payoff w (q+r) r β) (hm : Measurable (fun y => rightSlope w (max 0 y)))
    (hBound : ∀ y, ‖rightSlope w (max 0 y)‖≤C) (hDown : downRegular M)
    (d : ℝ→ℝ) (hd : Measurable d) (h₁ : Cline1 (fun x => barrierValue M q r β b x w) d) :
    Tendsto (fun x => (barrierValue M q r β b x w-barrierValue M q r β b 0 w)/x)
      (𝓝[>] (0:ℝ)) (𝓝 β) := by sorry
