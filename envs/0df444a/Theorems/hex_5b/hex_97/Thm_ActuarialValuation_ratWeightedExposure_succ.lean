-- Prove2me | Theorems.hex_5b.hex_97.Thm_ActuarialValuation_ratWeightedExposure_succ
-- name    : ActuarialValuation.ratWeightedExposure_succ
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T09:43:06.454416+00:00
-- url     : https://prove2.me/theorems/5b972642-78a9-439b-a6cb-8c0bc9be02a1
-- title:
--   Class relativities and aggregate technical premium: ratWeightedExposure_succ
-- statement:
--   Adding one class increases weighted exposure by its own exposure-relativity product. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   W_{n+1}=W_n+e_nr_n
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 1. Actuarial Standards Board, ASOP 53 Estimating Future Costs for Prospective Property/Casualty Risk Transfer and Risk Retention (2017), Section 3.7, https://www.actuarialstandardsboard.org/asops/estimating-future-costs-prospective-propertycasualty-risk-transfer-risk-retention/; Casualty Actuarial Society, Basic Ratemaking presentation (2012), https://www.airc.org.tw/newsfiles/BasicRatemakingI.pdf. Parent topic: General insurance loss-cost pricing, exposure-weighted class relativities and exact pure premium calibration. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuarialstandardsboard.org/asops/estimating-future-costs-prospective-propertycasualty-risk-transfer-risk-retention/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_54.hex_12.Def_actuarial_ratWeightedExposure

namespace ActuarialValuation

theorem ratWeightedExposure_succ (e r : ℕ → ℝ) (n : ℕ) : ratWeightedExposure e r (n+1) = ratWeightedExposure e r n + e n * r n := by sorry

end ActuarialValuation
