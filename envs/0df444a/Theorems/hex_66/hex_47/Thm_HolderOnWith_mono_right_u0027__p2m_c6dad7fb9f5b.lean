-- Prove2me | Theorems.hex_66.hex_47.Thm_HolderOnWith_mono_right_u0027__p2m_c6dad7fb9f5b
-- name    : HolderOnWith.mono_right_u0027__p2m_c6dad7fb9f5b
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:20:55.104427+00:00
-- url     : https://prove2.me/theorems/6647ef67-5adc-56de-a400-c3d23cb9ab52
-- title:
--   Holder On With: mono right
-- statement:
--   The source theorem `HolderOnWith.mono_right'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L86-L95

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem HolderOnWith.mono_right_u0027__p2m_c6dad7fb9f5b {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {C r s : ℝ≥0} {t : Set X} (hf : HolderOnWith C r f t) (hs : s ≤ r)
    {C' : ℝ≥0} (ht : ∀ ⦃x⦄, x ∈ t → ∀ ⦃y⦄, y ∈ t → edist x y ≤ C') :
    ∃ C', HolderOnWith C' s f t := by sorry
