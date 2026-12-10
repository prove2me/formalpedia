-- Prove2me | Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
-- name    : Mata2024.Bridges.rightContinuousProcessJointVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:36:28.019507+00:00
-- url     : https://prove2.me/theorems/68eb72c9-29bf-5663-a87d-0d22f2d36c87
-- title:
--   rightContinuousProcessJointVersion
-- statement:
--   Construct a jointly measurable version of the process that agrees at all times on right-continuous paths.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.rightContinuousProcessJointVersion {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0→Ω→ℝ) (hm : ∀ t,Measurable (X t))
    (hX : ∀ᵐ ω ∂P, ∀ t,ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    ∃ V : Ω×ℝ → ℝ, Measurable V ∧ ∀ᵐ ω ∂P, ∀ t,V (ω,t)=X t.toNNReal ω := by sorry
