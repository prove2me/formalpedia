-- Prove2me | Theorems.hex_5f.hex_d1.Thm_neBot_comap_nhds
-- name    : neBot_comap_nhds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:50:41.802216+00:00
-- url     : https://prove2.me/theorems/5fd18115-eec0-45af-81ed-9b28e5d7651e
-- title:
--   ne Bot comap nhds
-- statement:
--   The source theorem `neBot_comap_nhds` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L19-L20

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem neBot_comap_nhds (hs : Dense s) (x : X) : ((𝓝 x).comap ((↑) : s → X)).NeBot := by sorry
