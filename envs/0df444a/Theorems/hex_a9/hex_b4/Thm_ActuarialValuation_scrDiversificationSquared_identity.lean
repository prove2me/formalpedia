-- Prove2me | Theorems.hex_a9.hex_b4.Thm_ActuarialValuation_scrDiversificationSquared_identity
-- name    : ActuarialValuation.scrDiversificationSquared_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:15:15.106996+00:00
-- url     : https://prove2.me/theorems/a9b4c7d2-05f6-4746-b7af-b42bf4ce567d
-- title:
--   Diversification gains and pairwise correlation bounds: scrDiversificationSquared_identity
-- statement:
--   The exact two-risk diversification difference is proportional to capital product and one minus correlation. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   D^2=2(1-\rho)C_1C_2
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. European Union (2009), Solvency II Directive 2009/138/EC, Article 104 and Annex IV, https://eur-lex.europa.eu/legal-content/EN/TXT/?uri=CELEX:32009L0138; Bank of England Prudential Regulation Authority (2024), Standard Formula Annexes, https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf. Parent topic: Correlation-based insurance capital aggregation, systematic cross terms, quadratic risk charges and diversification benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6a.hex_57.Def_actuarial_scrDiversificationSquared
import Definitions.hex_51.hex_fc.Def_actuarial_scrCorrelationGap

namespace ActuarialValuation

theorem scrDiversificationSquared_identity (rho a b : ℝ) : scrDiversificationSquared rho a b = 2 * scrCorrelationGap rho * a * b := by sorry

end ActuarialValuation
