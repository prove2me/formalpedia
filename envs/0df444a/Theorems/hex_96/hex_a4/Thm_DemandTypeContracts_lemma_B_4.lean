-- Prove2me | Theorems.hex_96.hex_a4.Thm_DemandTypeContracts_lemma_B_4
-- name    : DemandTypeContracts.lemma_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:00.117484+00:00
-- url     : https://prove2.me/theorems/96a4f54c-ce43-5fc8-8dea-68adbd4a8d9c
-- title:
--   Lemma B.4 — supermodular separation example
-- statement:
--   Some monotone nonnegative set function on three actions is supermodular but neither ultra nor GSC.
--
--   Differences from the source:
--   - reading: a set function f : 2^[3] → R≥0 → a monotone set function f : 2^[3] → R≥0; reason: the paper focuses on monotone set functions (p. 7) and its witness for Lemma B.4 is monotone; a non-monotone witness can make the p ≥ 0 class conditions hold vacuously
-- source:
--   arXiv:2604.15125v1, Lemma B.4, p. 24

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma B.4, p. 24; the witness is a monotone set function (the
paper's standing focus, p. 7, and its example is monotone). -/
theorem lemma_B_4 :
    ∃ f : Valuation 3, MonotoneValuation f ∧ IsSupermodular f ∧ ¬ IsUltra f ∧ ¬ IsGSC f := by sorry

end DemandTypeContracts
