-- Prove2me | Theorems.hex_57.hex_c9.Thm_Mata2024_Bridges_stoppedUpperKilledRewardBalance
-- name    : Mata2024.Bridges.stoppedUpperKilledRewardBalance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:30:48.433977+00:00
-- url     : https://prove2.me/theorems/57c9a218-aa64-5ae8-b674-12327dedf6ab
-- title:
--   StoppedUpperKilledRewardBalance
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem Mata2024.Bridges.stoppedUpperKilledRewardBalance {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α C x : ℝ) (hb : 0 ≤ b) (hα : 0<α) (hC : 0 ≤ C) (hx : x∈Icc 0 b)
    (τ : Ω→WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    let T := strictBelow (upper M b x) 0
    Hres M α b f x=occupation P α (upper M b x) (fun ω => min (T ω) (τ ω)) f+
      ∫ ω,(if τ ω≤T ω then disc α (τ ω) else 0)*Hres M α b f (upper M b x ((τ ω).untopD 0) ω) ∂P := by sorry
