-- Prove2me | Theorems.hex_6f.hex_90.Thm_DistPrefMarket_proposition_7
-- name    : DistPrefMarket.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:30.202505+00:00
-- url     : https://prove2.me/theorems/6f90501d-c0c4-5bb7-8ef7-04862f5cd5e0
-- title:
--   Proposition 7 — graded floors-and-ceilings preference
-- statement:
--   With exactly one trait per student and valid floors and ceilings, for every penalty $\eta\ge0$, including $\eta=0$, the graded floors-and-ceilings preference satisfies upper bound, maximizer, and coherence.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Proposition 7, p. 33, PDF 33

import Definitions.hex_cf.hex_c6.Def_DistPrefMarket_IndexPreference

namespace DistPrefMarket

/-- Proposition 7 (arXiv:2602.08035v3, p. 33): for every `η ≥ 0`, including `η = 0`, the
graded floors-and-ceilings preference has all three structural properties. -/
theorem proposition_7 {Student Trait : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] [Fintype Trait] [DecidableEq Trait]
    (M : SchoolModel Student) (τ : Student → Trait) (L U : Trait → ℕ) (η : ℝ)
    (hη : 0 ≤ η) (hbounds : ValidBounds L U)
    (hpref : ∀ A B, M.pref A B ↔ FloorsCeilingsPreference M.q η τ L U A B) :
    HasUpperBound M ∧ HasMaximizer M ∧ HasCoherence M := by sorry

end DistPrefMarket
