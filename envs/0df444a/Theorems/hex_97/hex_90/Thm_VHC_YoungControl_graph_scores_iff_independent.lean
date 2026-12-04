-- Prove2me | Theorems.hex_97.hex_90.Thm_VHC_YoungControl_graph_scores_iff_independent
-- name    : VHC.YoungControl.graph_scores_iff_independent
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:27:39.080115+00:00
-- url     : https://prove2.me/theorems/9790addf-892a-54f4-80e1-cbd2014ec4a6
-- title:
--   Independent sets characterize the two designated Young scores under control
-- statement:
--   For each of the two explicit graph-election maps, a legal vertex control succeeds exactly when a corresponding voter control can give the preferred candidate Young score at least two and at least the rival score. All auxiliary candidates have already been handled separately.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_a9.hex_ab.Def_VHC_YoungScoreComparison
open VHC VHC.YoungControl

theorem VHC.YoungControl.graph_scores_iff_independent : (∀ x, ISMemberAdd x ↔ CCAV true scoreTest (graphAddElection x)) ∧
    (∀ x, ISMemberDelete x ↔ CCDV scoreTest (graphDelElection x)) := by sorry
