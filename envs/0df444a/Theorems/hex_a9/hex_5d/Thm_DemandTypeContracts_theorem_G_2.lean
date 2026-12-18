-- Prove2me | Theorems.hex_a9.hex_5d.Thm_DemandTypeContracts_theorem_G_2
-- name    : DemandTypeContracts.theorem_G_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:40.447692+00:00
-- url     : https://prove2.me/theorems/a95dd2c4-6f8f-5f12-a7fa-9157f653ca9d
-- title:
--   Theorem G.2 — budget-additive mixed-sign facet
-- statement:
--   For distinct primes q and r and disjoint bundles Q and R of those sizes, a budget-additive success-probability function has characteristic-vector difference chi_Q-chi_R as a geometric facet normal.
--
--   Differences from the source: none.
-- source:
--   arXiv:2604.15125v1, Theorem G.2, p. 36

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Theorem G.2, p. 36. -/
theorem theorem_G_2 :
    ∀ {n q r : ℕ} (Q R : Bundle n), Nat.Prime q → Nat.Prime r → q ≠ r →
      Disjoint Q R → Q.card = q → R.card = r →
      ∃ f : Valuation n, IsSuccessProbability f ∧ IsBudgetAdditive f ∧
        (fun i => indicator Q i - indicator R i) ∈ facetNormals f := by sorry

end DemandTypeContracts
