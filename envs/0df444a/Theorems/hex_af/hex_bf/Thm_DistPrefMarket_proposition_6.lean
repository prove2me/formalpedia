-- Prove2me | Theorems.hex_af.hex_bf.Thm_DistPrefMarket_proposition_6
-- name    : DistPrefMarket.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:12.944667+00:00
-- url     : https://prove2.me/theorems/afbfd417-c07a-578c-ac17-8c3227d87b8f
-- title:
--   Proposition 6 — dichotomous floors-and-ceilings preference
-- statement:
--   With exactly one trait per student and valid nonnegative integer floors and ceilings, the hard feasible/infeasible preference satisfies upper bound and maximizer. It does not assert coherence.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Proposition 6, p. 32, PDF 32

import Definitions.hex_cf.hex_c6.Def_DistPrefMarket_IndexPreference

namespace DistPrefMarket

/-- Proposition 6 (arXiv:2602.08035v3, p. 32): the hard feasible/infeasible preference has
upper bound and maximizer. Coherence is intentionally not concluded. -/
theorem proposition_6 {Student Trait : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] [Fintype Trait] [DecidableEq Trait]
    (M : SchoolModel Student) (τ : Student → Trait) (L U : Trait → ℕ)
    (hbounds : ValidBounds L U)
    (hpref : ∀ A B, M.pref A B ↔ DichotomousPreference M.q τ L U A B) :
    HasUpperBound M ∧ HasMaximizer M := by sorry

end DistPrefMarket
