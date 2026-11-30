-- Prove2me | Theorems.hex_9d.hex_9e.Thm_MemHolder_mono_u0027__p2m_007295443398
-- name    : MemHolder.mono_u0027__p2m_007295443398
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:09:01.209153+00:00
-- url     : https://prove2.me/theorems/9d9e6bf3-00fa-4a80-9fda-f5b07672b799
-- title:
--   Mem Holder: mono
-- statement:
--   The source theorem `MemHolder.mono'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L70-L77

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem MemHolder.mono_u0027__p2m_007295443398 {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {r s : ℝ≥0} (hf : MemHolder r f) (hs : s ≤ r) {C' : ℝ≥0}
    (hX : ∀ x y : X, edist x y ≤ C') :
    MemHolder s f := by sorry
