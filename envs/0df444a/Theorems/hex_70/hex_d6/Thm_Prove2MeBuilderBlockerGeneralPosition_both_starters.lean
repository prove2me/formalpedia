-- Prove2me | Theorems.hex_70.hex_d6.Thm_Prove2MeBuilderBlockerGeneralPosition_both_starters
-- name    : Prove2MeBuilderBlockerGeneralPosition.both_starters
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:47:55.983273+00:00
-- url     : https://prove2.me/theorems/70d64d7d-72f9-5198-afd5-f7f3ab391dfe
-- title:
--   PSPACE-completeness when Builder starts and when Blocker starts
-- statement:
--   For either starting player, deciding if optimal play from the empty set on a diameter-two graph reaches at least the given final cardinality is PSPACE-complete. [Original source](https://arxiv.org/abs/2310.19949v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/builder-blocker-general-position-complexity/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/builder-blocker-general-position-complexity/AUDIT.md)
-- source:
--   Klavžar, Tian and Tuite, arXiv Conjecture 5.5 and published Conjecture 11, https://arxiv.org/abs/2310.19949v2

import Definitions.hex_56.hex_6f.Def_Prove2MeBuilderBlockerGeneralPosition

open Prove2MeBuilderBlockerGeneralPosition

open scoped BigOperators

theorem Prove2MeBuilderBlockerGeneralPosition.both_starters (builderStarts : Bool) : PSPACEComplete (language builderStarts) := by sorry
