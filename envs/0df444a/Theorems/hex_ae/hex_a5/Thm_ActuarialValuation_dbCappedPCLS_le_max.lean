-- Prove2me | Theorems.hex_ae.hex_a5.Thm_ActuarialValuation_dbCappedPCLS_le_max
-- name    : ActuarialValuation.dbCappedPCLS_le_max
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:31:51.483371+00:00
-- url     : https://prove2.me/theorems/aea5eb00-ce27-4893-9088-4629375f53ad
-- title:
--   dbCappedPCLS le max
-- statement:
--   Original derived theorem for UK DB pension valuation. The allowance cap cannot increase cash above the base applicable amount. In the published mission the exact Lean binders and all positivity conditions determine the actuarial model. This proposition is a new derived finite or real-algebraic statement and is not asserted to be a numbered theorem in a pension statute.
--
--   Mathematical relation:
--
--   $$
--   L_{\rm cap}\le L_{\max}
--   $$
-- source:
--   Original derived result. HMRC PTM063240 formula 20fg/(20+3f), 25% DB entitlement, LSA and separate tranche reductions. HMRC Pensions Tax Manual PTM063240 (updated 24 August 2026), defined-benefits PCLS applicable amount; Dickson, Hardy and Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 9, https://www.gov.uk/hmrc-internal-manuals/pensions-tax-manual/ptm063240. Specific Lean statement is a new formal derivation, not a verbatim source theorem. Supporting exact source-page context: DB_Pension_Tax_Free_Cash.pdf, introductory scheme commutation model page 1; HMRC PTM063240 applicable amount online (not separately paginated)..

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_ef.hex_1c.Def_actuarial_dbHMRCMaximumCash
import Definitions.hex_77.hex_2b.Def_actuarial_dbCappedPCLS

namespace ActuarialValuation

theorem dbCappedPCLS_le_max (g f A : ℝ) :
  dbCappedPCLS g f A ≤ dbHMRCMaximumCash g f := by sorry

end ActuarialValuation
