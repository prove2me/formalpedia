-- Prove2me | Theorems.hex_7b.hex_20.Thm_eventually_nhdsGT
-- name    : eventually_nhdsGT
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:35:50.047756+00:00
-- url     : https://prove2.me/theorems/7b20f782-9a44-4f4e-aeb5-a9f754608a3c
-- title:
--   eventually nhds GT
-- statement:
--   The source theorem `eventually_nhdsGT` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L11-L14

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

theorem eventually_nhdsGT {α : Type*} [TopologicalSpace α] [LinearOrder α] [ClosedIciTopology α]
    {a b : α} (hab : a < b) {p : α → Prop} (h : ∀ x ∈ Set.Ioc a b, p x) :
    ∀ᶠ x in 𝓝[>] a, p x := by sorry
