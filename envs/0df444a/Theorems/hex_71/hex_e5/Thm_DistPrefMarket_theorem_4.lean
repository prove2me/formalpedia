-- Prove2me | Theorems.hex_71.hex_e5.Thm_DistPrefMarket_theorem_4
-- name    : DistPrefMarket.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:06.15753+00:00
-- url     : https://prove2.me/theorems/71e5d7e7-65a7-5a06-b450-eed72ec65c14
-- title:
--   Theorem 4 — revealed-priority characterization
-- statement:
--   Under upper bound and maximizer, a valid choice rule is non-wasteful, distributionally maximal, and revealed-priority acyclic if and only if it equals the distributional choice rule for some strict priority ranking.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Theorem 4, p. 19, PDF 19

import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

/-- Theorem 4 (arXiv:2602.08035v3, p. 19): the three behavior axioms characterize exactly
the distributional choice rules for some strict priority ranking. -/
theorem theorem_4 {Student : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] (M : SchoolModel Student) (hub : HasUpperBound M)
    (hmax : HasMaximizer M) (Ch : ChoiceRule Student) (hCh : IsChoiceRule M Ch) :
    (NonWasteful M Ch ∧ DistributionallyMaximal M Ch ∧ RevealedPriorityAcyclic M Ch) ↔
      ∃ π : LinearOrder Student, Ch = distributionalChoice M π := by sorry

end DistPrefMarket
