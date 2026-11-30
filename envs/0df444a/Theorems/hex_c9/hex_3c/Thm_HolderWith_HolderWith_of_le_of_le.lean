-- Prove2me | Theorems.hex_c9.hex_3c.Thm_HolderWith_HolderWith_of_le_of_le
-- name    : HolderWith.HolderWith_of_le_of_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:20:55.151777+00:00
-- url     : https://prove2.me/theorems/c93c1560-c092-5cc5-b137-28528613b8f5
-- title:
--   Holder With: Holder With of le of le
-- statement:
--   The source theorem `HolderWith.HolderWith_of_le_of_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L97-L113

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem HolderWith.HolderWith_of_le_of_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {C₁ C₂ r s t : ℝ≥0} (hf₁ : HolderWith C₁ r f) (hf₂ : HolderWith C₂ t f)
    (hrs : r ≤ s) (hst : s ≤ t) : HolderWith (max C₁ C₂) s f := by sorry
