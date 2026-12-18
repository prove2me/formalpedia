-- Prove2me | Theorems.hex_88.hex_fe.Thm_DistPrefMarket_proposition_8
-- name    : DistPrefMarket.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:38.309981+00:00
-- url     : https://prove2.me/theorems/88fe062f-f672-5e2e-9a5c-fdcca17f7ea0
-- title:
--   Proposition 8 — q-ordinal concavity implies the three properties
-- statement:
--   If the value function on fixed-cardinality trait compositions is q-ordinally concave, its induced distributional preference satisfies upper bound, maximizer, and coherence.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Proposition 8, p. 35, PDF 35

import Definitions.hex_cf.hex_c6.Def_DistPrefMarket_IndexPreference

namespace DistPrefMarket

/-- Proposition 8 (arXiv:2602.08035v3, p. 35): q-ordinal concavity implies all three
structural properties for the induced fixed-cardinality preference. -/
theorem proposition_8 {Student Trait : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] [Fintype Trait] [DecidableEq Trait]
    (M : SchoolModel Student) (τ : Student → Trait) (Φ : (Trait → ℕ) → ℝ)
    (hconc : QOrdinalConcave M.q Φ)
    (hpref : ∀ A B, M.pref A B ↔ ValueInducedPreference M.q τ Φ A B) :
    HasUpperBound M ∧ HasMaximizer M ∧ HasCoherence M := by sorry

end DistPrefMarket
