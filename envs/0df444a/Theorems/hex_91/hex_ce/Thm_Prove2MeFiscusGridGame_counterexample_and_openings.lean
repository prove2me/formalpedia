-- Prove2me | Theorems.hex_91.hex_ce.Thm_Prove2MeFiscusGridGame_counterexample_and_openings
-- name    : Prove2MeFiscusGridGame.counterexample_and_openings
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:03.969538+00:00
-- url     : https://prove2.me/theorems/91ce9d69-214e-5a5f-9bac-01c09d49efb3
-- title:
--   First-player win and the exact set of winning openings
-- statement:
--   In the normal-play domination game on a 2 by 7 ladder, the first player wins from the empty position. An opening is winning exactly when its column is the second or sixth, regardless of its row. [Original source](https://arxiv.org/html/2504.03448v2#S5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fiscus-grid-game/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fiscus-grid-game/FORMALIZATION.md)
-- source:
--   Fiscus, Hurlbert, Myzelev and Pence, The normal-play dominating set game on graphs, Conjecture 24, https://arxiv.org/html/2504.03448v2#S5

import Definitions.hex_12.hex_9d.Def_Prove2MeFiscusGridGame

open Prove2MeFiscusGridGame

open scoped BigOperators

theorem Prove2MeFiscusGridGame.counterexample_and_openings :
    Wins 14 ∅ ∧ ∀ v : Vertex, OpeningWins v ↔ (v.2.val=1 ∨ v.2.val=5) := by sorry
