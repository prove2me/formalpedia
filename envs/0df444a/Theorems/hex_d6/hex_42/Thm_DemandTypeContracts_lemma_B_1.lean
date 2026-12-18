-- Prove2me | Theorems.hex_d6.hex_42.Thm_DemandTypeContracts_lemma_B_1
-- name    : DemandTypeContracts.lemma_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:30.588346+00:00
-- url     : https://prove2.me/theorems/d642de0a-3fcf-5751-8d09-1b815c55cd95
-- title:
--   Lemma B.1 — ASC separation example
-- statement:
--   Some monotone nonnegative set function on three actions is ASC but is neither ultra, supermodular, nor GSC+.
--
--   Differences from the source:
--   - reading: a set function f : 2^[3] → R≥0 → a monotone set function f : 2^[3] → R≥0; reason: the paper focuses on monotone set functions (p. 7) and its witness for Lemma B.1 is monotone; a non-monotone witness can make the p ≥ 0 class conditions hold vacuously
-- source:
--   arXiv:2604.15125v1, Lemma B.1, p. 23

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma B.1, p. 23; the witness is a monotone set function (the
paper's standing focus, p. 7, and its example is monotone). -/
theorem lemma_B_1 :
    ∃ f : Valuation 3, MonotoneValuation f ∧ IsASC f ∧ ¬ IsUltra f ∧ ¬ IsSupermodular f ∧ ¬ IsGSCPlus f := by sorry

end DemandTypeContracts
