-- Prove2me | Theorems.hex_b8.hex_31.Thm_FiniteSeedSingleMark_exact_budget
-- name    : FiniteSeedSingleMark.exact_budget
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:39:21.791879+00:00
-- url     : https://prove2.me/theorems/b831133a-a027-5663-8854-a49db967dd6e
-- title:
--   Exact adaptive single-mark query budget with finitely many fair random seeds
-- statement:
--   For M black-box bits promised either all zero or exactly one marked bit, consider any adaptive randomized algorithm using at most b independent fair random bits and at most q oracle queries on every run. Let N = 2^b. If at most A of the N random seeds yield a false positive on the all-zero input and, for each marked coordinate separately, at most B seeds yield a false negative, where A,B ≤ N, then such an algorithm exists exactly when q is at least the following minimum: zero if A+B ≥ N, and otherwise ceil(M(N−A−B)/(N−A)). Both necessity and attainability are included. The query policy may adapt to previous answers and may stop early; repeated queries count toward the budget.
-- source:
--   Research events P03:317 and P03:318, source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_b0.hex_5f.Def_T69P03FiniteSeed

theorem FiniteSeedSingleMark.exact_budget : FiniteSeedSingleMark.ExactBudgetStatement := by sorry
