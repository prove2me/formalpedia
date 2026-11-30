-- Prove2me | Theorems.hex_9e.hex_47.Thm_HolderOnWith_mono_right
-- name    : HolderOnWith.mono_right
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:20:55.127052+00:00
-- url     : https://prove2.me/theorems/9e473e95-c39d-50ef-af7e-d24e1b1a00e4
-- title:
--   Holder On With: mono right
-- statement:
--   The source theorem `HolderOnWith.mono_right` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L79-L84

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem HolderOnWith.mono_right {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {C r s : ℝ≥0} {t : Set X} (hf : HolderOnWith C r f t) (hs : s ≤ r)
    (ht : IsBounded t) : ∃ C', HolderOnWith C' s f t := by sorry
