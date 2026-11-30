-- Prove2me | Theorems.hex_72.hex_56.Thm_WithTop_biInf_le_coe_iff_of_nhdsGT_eq_bot
-- name    : WithTop.biInf_le_coe_iff_of_nhdsGT_eq_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:23:20.947051+00:00
-- url     : https://prove2.me/theorems/7256c7ae-72f8-4eaa-a653-e33331d73382
-- title:
--   With Top: bi Inf le coe iff of nhds GT eq bot
-- statement:
--   The source theorem `WithTop.biInf_le_coe_iff_of_nhdsGT_eq_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/IsStoppingTime.lean#L14-L43

import Mathlib.Probability.Process.Stopping



open MeasureTheory

open Filter Topology in

theorem WithTop.biInf_le_coe_iff_of_nhdsGT_eq_bot {ι κ : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {s : Set κ}
    {x : κ → WithTop ι} {i : ι} (hi : 𝓝[>] i = ⊥) :
    ⨅ n ∈ s, x n ≤ i ↔ ∃ n ∈ s, x n ≤ i := by sorry
