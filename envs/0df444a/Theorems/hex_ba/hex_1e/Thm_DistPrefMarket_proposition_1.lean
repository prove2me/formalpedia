-- Prove2me | Theorems.hex_ba.hex_1e.Thm_DistPrefMarket_proposition_1
-- name    : DistPrefMarket.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:41.784312+00:00
-- url     : https://prove2.me/theorems/ba1ec7a5-0481-550e-ab77-17204ceec060
-- title:
--   Proposition 1 — characterization of the upper-bound property
-- statement:
--   The upper-bound property holds if and only if, for every applicant pool, all frontier cohorts are mutually indifferent and every frontier cohort is strictly preferred to every non-frontier non-wasteful cohort.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Proposition 1, pp. 15–16, PDF 15–16

import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

/-- Proposition 1 (arXiv:2602.08035v3, pp. 15–16): upper bound is equivalent to mutual
indifference on each frontier and strict dominance of every nonfrontier non-wasteful set. -/
theorem proposition_1 {Student : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] (M : SchoolModel Student) :
    HasUpperBound M ↔
      ∀ A,
        (∀ B, B ∈ frontier M A → ∀ C, C ∈ frontier M A → Indifferent M B C) ∧
        (∀ B, B ∈ frontier M A → ∀ C, C ∈ nonwastefulSets M A →
          C ∉ frontier M A → StrictPref M B C) := by sorry

end DistPrefMarket
