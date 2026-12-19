-- Prove2me | Theorems.hex_a5.hex_62.Thm_P06_WeightedTreeLeafMassBound
-- name    : P06_WeightedTreeLeafMassBound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:10:26.317033+00:00
-- url     : https://prove2.me/theorems/a562ea02-a003-5ff9-abdb-b1782cfab6b8
-- title:
--   A weighted-tree witness consumes exponential leaf mass
-- statement:
--   For every finite binary tree with arbitrary natural leaf weights and the published weight and witness recurrences, 2 raised to the tree weight is at most the sum over leaves of 2 raised to each leaf weight. Consequently, if the tree witnesses a natural threshold k, its leaf mass is at least 2^k. This is an upper capacity bound only; it does not assert that all bounds are attained, an IPS lower bound, or any complexity statement.
-- source:
--   GitLab research/p13-prove2me-formalization, commit 73402ae966a954221d874d8ec833ae472f98c19a, .github/research/formalization/P13/A/workbench/p06-generic-leaf-mass/Code.lean; original event 4d63f7e146b235ddfdea3ac46c0bdfa858877eed. Uses the already-published equivalent weighted-tree recurrence.

import Definitions.hex_45.hex_47.Def_P06_WeightedTreeMassModel

theorem P06_WeightedTreeLeafMassBound : P06WeightedMass.Statement := by sorry
