-- Prove2me | Theorems.hex_7f.hex_6a.Thm_DemandTypeContracts_theorem_G_1
-- name    : DemandTypeContracts.theorem_G_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:28.981879+00:00
-- url     : https://prove2.me/theorems/7f6ab527-6105-5249-a795-07527295721c
-- title:
--   Theorem G.1 — mixed-sign vectors occur for coverage functions
-- statement:
--   Every ternary vector with a positive and a negative coordinate is a geometric facet normal of some nonnegative coverage function.
--
--   Differences from the source: none.
-- source:
--   arXiv:2604.15125v1, Theorem G.1, p. 35

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Theorem G.1, p. 35. -/
theorem theorem_G_1 :
    ∀ {n : ℕ} (v : SignedVector n), IsTernary v →
      0 < positiveCount v → 0 < negativeCount v →
      ∃ f : Valuation n, NonnegativeValuation f ∧ IsCoverage f ∧ v ∈ facetNormals f := by sorry

end DemandTypeContracts
