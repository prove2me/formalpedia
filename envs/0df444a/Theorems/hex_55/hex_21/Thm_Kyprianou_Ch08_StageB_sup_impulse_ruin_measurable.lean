-- Prove2me | Theorems.hex_55.hex_21.Thm_Kyprianou_Ch08_StageB_sup_impulse_ruin_measurable
-- name    : Kyprianou.Ch08.StageB.sup_impulse_ruin_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:45:20.690615+00:00
-- url     : https://prove2.me/theorems/55217ca4-a94a-54ee-af37-33de26362c59
-- title:
--   Measurable actual strict ruin clock of the dividend grid policy
-- statement:
--   The strict ruin clock of the grid-policy reserve is measurable when the driving process is right-continuous with measurable sections and compact upper bounds.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_27.hex_50.Thm_Kyprianou_Ch08_StageB_sup_impulse_payments_right_continuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.sup_impulse_ruin_measurable {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (x a d : ℝ) (hd : 0 < d)
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t)
    (hb : ∀ (ω : Ω) (t : ℝ≥0), BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s ω}) :
    @Measurable Ω ℝ≥0∞ _ _ (supImpulseRuin X x a d) := by sorry
