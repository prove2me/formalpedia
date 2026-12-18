-- Prove2me | Theorems.hex_9a.hex_a4.Thm_DemandTypeContracts_lemma_B_7
-- name    : DemandTypeContracts.lemma_B_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:36.689588+00:00
-- url     : https://prove2.me/theorems/9aa46cc2-9342-57cc-933e-57e98b480d4f
-- title:
--   Lemma B.7 — ultra, supermodular and GSC but not GS
-- statement:
--   Some monotone nonnegative set function on three actions is ultra, supermodular and GSC but not gross substitutes.
--
--   Differences from the source:
--   - reading: a set function f : 2^[3] → R≥0 → a monotone set function f : 2^[3] → R≥0; reason: the paper focuses on monotone set functions (p. 7) and its witness for Lemma B.7 is monotone; a non-monotone witness can make the p ≥ 0 class conditions hold vacuously
-- source:
--   arXiv:2604.15125v1, Lemma B.7, p. 25

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma B.7, p. 25; the witness is a monotone set function (the
paper's standing focus, p. 7, and its example is monotone). -/
theorem lemma_B_7 :
    ∃ f : Valuation 3, MonotoneValuation f ∧ IsUltra f ∧ IsSupermodular f ∧ IsGSC f ∧ ¬ IsGrossSubstitutes f := by sorry

end DemandTypeContracts
