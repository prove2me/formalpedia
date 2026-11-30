-- Prove2me | Theorems.hex_c5.hex_6e.Thm_TunnellMap_Examples41_costCounters_41
-- name    : TunnellMap.Examples41.costCounters_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:41:34.553074+00:00
-- url     : https://prove2.me/theorems/c56eda6d-1149-54ed-96c4-a50e9f578600
-- title:
--   Examples41: cost Counters 41
-- statement:
--   **The three cost counters of the actual `n = 41` run.**  Six
--   proposal-processing steps, six generator advances, and only *two* held-key
--   comparisons.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L230-L234
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L230-L234

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.costCounters_41 :
    proposalSteps41 = 6 ∧ generatorAdvances41 = 6 ∧ heldKeyComparisons41 = 2 := by sorry
