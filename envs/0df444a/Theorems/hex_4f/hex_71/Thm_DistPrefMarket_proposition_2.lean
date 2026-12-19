-- Prove2me | Theorems.hex_4f.hex_71.Thm_DistPrefMarket_proposition_2
-- name    : DistPrefMarket.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:17.619756+00:00
-- url     : https://prove2.me/theorems/4f7107b6-2029-5b9c-a5c9-0573c761f4d5
-- title:
--   Proposition 2 — frontier matroid bases characterize maximizer
-- statement:
--   Under the upper-bound property, the maximizer property holds if and only if the frontier of every applicant pool forms the bases of a matroid on that pool.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Proposition 2, p. 16, PDF 16

import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

/-- Proposition 2 (arXiv:2602.08035v3, p. 16): under upper bound, maximizer is equivalent
to every frontier being the bases of a matroid on its applicant pool. -/
theorem proposition_2 {Student : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] (M : SchoolModel Student) (hub : HasUpperBound M) :
    HasMaximizer M ↔ ∀ A, IsMatroidBases A (frontier M A) := by sorry

end DistPrefMarket
