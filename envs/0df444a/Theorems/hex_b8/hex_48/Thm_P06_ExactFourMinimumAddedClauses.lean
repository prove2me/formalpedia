-- Prove2me | Theorems.hex_b8.hex_48.Thm_P06_ExactFourMinimumAddedClauses
-- name    : P06_ExactFourMinimumAddedClauses
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:20:31.165365+00:00
-- url     : https://prove2.me/theorems/b8487a26-d8d7-5b71-95c6-a9e7ef965893
-- title:
--   Joint minimum of fresh variables and added clauses for fresh-covered exact-four completions
-- statement:
--   Fix any finite deficit list ds of sum D. Every ProfileFamily with g fresh variables and k actual clause occurrences satisfies 3k = D + 4g, without requiring fresh coverage. Write F = fullMinimum ds and K = floor((D + 4F)/3). A fresh-covered positive family attains both minima and satisfies ExtendsAll, SatEquivalent and IPSInvariant. Every fresh-covered ProfileFamily with those same deficits has (g,k) = (F + 3t,K + 4t) for some natural t; in particular k is at least K, with equality exactly when g = F. For any finite signed input f, use its truncated deficits max(4 minus the occurrence count, 0). Among SignedCompetitor additions whose sign erasures satisfy the same profile and fresh coverage, a positive addition attains both minima with IPSInvariant, and the same excess and equality laws hold for every signed competitor. Only added clauses are counted. No claim is made about the appended formula or the optimality of families without fresh coverage.
-- source:
--   Count actual occurrences in the public profile model and combine the identity with the public fresh-variable optimum. Apply the resulting bounds to the public signed competitor model.

import Definitions.hex_e5.hex_3a.Def_P06_MinimumAddedClausesModel

theorem P06_ExactFourMinimumAddedClauses : MinimumAddedClauses.Statement := by sorry
