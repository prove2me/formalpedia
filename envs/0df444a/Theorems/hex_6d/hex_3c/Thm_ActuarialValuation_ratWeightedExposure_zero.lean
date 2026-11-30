-- Prove2me | Theorems.hex_6d.hex_3c.Thm_ActuarialValuation_ratWeightedExposure_zero
-- name    : ActuarialValuation.ratWeightedExposure_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T09:42:53.037742+00:00
-- url     : https://prove2.me/theorems/6d3c8f0c-6567-47d6-82e2-03896a0b51d2
-- title:
--   Class relativities and aggregate technical premium: ratWeightedExposure_zero
-- statement:
--   Zero classes produce no relativity-weighted exposure. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   W_0=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 1. Actuarial Standards Board, ASOP 53 Estimating Future Costs for Prospective Property/Casualty Risk Transfer and Risk Retention (2017), Section 3.7, https://www.actuarialstandardsboard.org/asops/estimating-future-costs-prospective-propertycasualty-risk-transfer-risk-retention/; Casualty Actuarial Society, Basic Ratemaking presentation (2012), https://www.airc.org.tw/newsfiles/BasicRatemakingI.pdf. Parent topic: General insurance loss-cost pricing, exposure-weighted class relativities and exact pure premium calibration. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuarialstandardsboard.org/asops/estimating-future-costs-prospective-propertycasualty-risk-transfer-risk-retention/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_54.hex_12.Def_actuarial_ratWeightedExposure

namespace ActuarialValuation

theorem ratWeightedExposure_zero (e r : ℕ → ℝ) : ratWeightedExposure e r 0 = 0 := by sorry

end ActuarialValuation
