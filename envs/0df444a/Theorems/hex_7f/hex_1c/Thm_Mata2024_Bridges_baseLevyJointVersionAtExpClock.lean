-- Prove2me | Theorems.hex_7f.hex_1c.Thm_Mata2024_Bridges_baseLevyJointVersionAtExpClock
-- name    : Mata2024.Bridges.baseLevyJointVersionAtExpClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:14:30.630069+00:00
-- url     : https://prove2.me/theorems/7f1c6ff8-bf8f-5330-b69f-e196fbe7b75a
-- title:
--   BaseLevyJointVersionAtExpClock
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

theorem Mata2024.Bridges.baseLevyJointVersionAtExpClock {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q : ℝ) (hq : 0<q) :
    ∃ V : Ω×ℝ→ℝ, Measurable V ∧ (∀ᵐ ω ∂P, ∀ t,V (ω,t)=M.X t.toNNReal ω) ∧
      ∀ a : ℝ,∀ᵐ ω ∂P, ∀ᵐ t ∂expMeasure q,V (ω,t)≠a := by sorry
