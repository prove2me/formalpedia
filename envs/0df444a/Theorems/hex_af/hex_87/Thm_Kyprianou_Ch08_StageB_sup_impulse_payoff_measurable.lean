-- Prove2me | Theorems.hex_af.hex_87.Thm_Kyprianou_Ch08_StageB_sup_impulse_payoff_measurable
-- name    : Kyprianou.Ch08.StageB.sup_impulse_payoff_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:02:14.917623+00:00
-- url     : https://prove2.me/theorems/af87054c-b8b9-4f27-96c5-ae6dc368b3bb
-- title:
--   Measurable terminal payoff of a strict-record impulse cap
-- statement:
--   For a pathwise right-continuous process with measurable sections and bounded paths on compact horizons, the discounted strict-ruin payoff of the fixed-spacing dividend cap is measurable.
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

theorem Kyprianou.Ch08.StageB.sup_impulse_payoff_measurable {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (q θ x a d : ℝ) (hd : 0 < d)
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t)
    (hb : ∀ (ω : Ω) (t : ℝ≥0), BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s ω}) :
    Measurable (supImpulsePayoff X q θ x a d) := by sorry
