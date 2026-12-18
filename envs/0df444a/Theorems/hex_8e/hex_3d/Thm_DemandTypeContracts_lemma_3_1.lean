-- Prove2me | Theorems.hex_8e.hex_3d.Thm_DemandTypeContracts_lemma_3_1
-- name    : DemandTypeContracts.lemma_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:03.278319+00:00
-- url     : https://prove2.me/theorems/8e3d9d52-4a04-5075-9fd8-e01aa995a3ca
-- title:
--   Lemma 3.1 — ASC strictly contains the union
-- statement:
--   Every ultra, gross-complements or GSC+ function in every positive dimension is ASC, and some monotone three-action ASC function belongs to none of the three classes.
--
--   Differences from the source:
--   - reading: a set function f : 2^[3] → R≥0 → a monotone set function f : 2^[3] → R≥0; reason: the paper focuses on monotone set functions (p. 7) and its witness for Lemma 3.1 (Lemma B.1) is monotone; a non-monotone witness can make the p ≥ 0 class conditions hold vacuously
-- source:
--   arXiv:2604.15125v1, Lemma 3.1, p. 15

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma 3.1, p. 15. The strictness witness is a monotone set
function, as in the paper's Lemma B.1. -/
theorem lemma_3_1 :
    (∀ n, 0 < n → ∀ f : Valuation n,
      (IsUltra f ∨ IsGrossComplements f ∨ IsGSCPlus f) → IsASC f) ∧
    ∃ f : Valuation 3, MonotoneValuation f ∧
      IsASC f ∧ ¬ IsUltra f ∧ ¬ IsGrossComplements f ∧ ¬ IsGSCPlus f := by sorry

end DemandTypeContracts
