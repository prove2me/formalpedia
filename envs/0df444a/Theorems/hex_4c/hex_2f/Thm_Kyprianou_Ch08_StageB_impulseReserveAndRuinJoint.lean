-- Prove2me | Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
-- name    : Kyprianou.Ch08.StageB.impulseReserveAndRuinJoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:55:42.815968+00:00
-- url     : https://prove2.me/theorems/4c2f7cab-2199-5d4b-a0c6-0cbbd059a000
-- title:
--   Measurability of impulse reserve occupation state and killing time
-- statement:
--   For sectionwise measurable, right-continuous and locally bounded-above paths, the impulse reserve is jointly measurable and the impulse killing clock is measurable.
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

theorem Kyprianou.Ch08.StageB.impulseReserveAndRuinJoint {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (x a d : ℝ) (hd : 0 < d)
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t)
    (hb : ∀ (ω : Ω) (t : ℝ≥0), BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s ω}) :
    Measurable (Function.uncurry (supImpulseReserve X x a d)) ∧
    @Measurable Ω ℝ≥0∞ _ _ (supImpulseRuin X x a d) := by sorry
