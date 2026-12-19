-- Prove2me | Theorems.hex_60.hex_2c.Thm_DemandTypeContracts_lemma_B_5
-- name    : DemandTypeContracts.lemma_B_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:55.107325+00:00
-- url     : https://prove2.me/theorems/602cf883-1fd2-55db-b734-4e94c7e7528b
-- title:
--   Lemma B.5 — GSC and supermodular but not ultra
-- statement:
--   Some monotone nonnegative set function on three actions is GSC and supermodular but not ultra.
--
--   Differences from the source:
--   - reading: a set function f : 2^[3] → R≥0 → a monotone set function f : 2^[3] → R≥0; reason: the paper focuses on monotone set functions (p. 7) and its witness for Lemma B.5 is monotone; a non-monotone witness can make the p ≥ 0 class conditions hold vacuously
-- source:
--   arXiv:2604.15125v1, Lemma B.5, p. 25

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma B.5, p. 25; the witness is a monotone set function (the
paper's standing focus, p. 7, and its example is monotone). -/
theorem lemma_B_5 :
    ∃ f : Valuation 3, MonotoneValuation f ∧ IsGSC f ∧ IsSupermodular f ∧ ¬ IsUltra f := by sorry

end DemandTypeContracts
