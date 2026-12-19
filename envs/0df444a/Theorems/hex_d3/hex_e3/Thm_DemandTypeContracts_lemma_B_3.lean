-- Prove2me | Theorems.hex_d3.hex_e3.Thm_DemandTypeContracts_lemma_B_3
-- name    : DemandTypeContracts.lemma_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:34.095713+00:00
-- url     : https://prove2.me/theorems/d3e3b775-7ec9-50fa-9f31-83bd914a8b3a
-- title:
--   Lemma B.3 — GSC separation example
-- statement:
--   Some monotone nonnegative set function on three actions is GSC but neither supermodular nor ultra.
--
--   Differences from the source:
--   - reading: a set function f : 2^[3] → R≥0 → a monotone set function f : 2^[3] → R≥0; reason: the paper focuses on monotone set functions (p. 7) and its witness for Lemma B.3 is monotone; a non-monotone witness can make the p ≥ 0 class conditions hold vacuously
-- source:
--   arXiv:2604.15125v1, Lemma B.3, p. 24

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma B.3, p. 24; the witness is a monotone set function (the
paper's standing focus, p. 7, and its example is monotone). -/
theorem lemma_B_3 :
    ∃ f : Valuation 3, MonotoneValuation f ∧ IsGSC f ∧ ¬ IsSupermodular f ∧ ¬ IsUltra f := by sorry

end DemandTypeContracts
