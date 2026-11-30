-- Prove2me | Theorems.hex_63.hex_cb.Thm_ActuarialValuation_scrCovarianceTerm_zero_rho
-- name    : ActuarialValuation.scrCovarianceTerm_zero_rho
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:12:40.35346+00:00
-- url     : https://prove2.me/theorems/63cb12ca-41ac-411c-8cb0-c057355bbad3
-- title:
--   Two-module capital charges and correlation cross terms: scrCovarianceTerm_zero_rho
-- statement:
--   No correlation gives zero cross term. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   \rho=0\Rightarrow T=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. European Union (2009), Solvency II Directive 2009/138/EC, Article 104 and Annex IV, https://eur-lex.europa.eu/legal-content/EN/TXT/?uri=CELEX:32009L0138; Bank of England Prudential Regulation Authority (2024), Standard Formula Annexes, https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf. Parent topic: Correlation-based insurance capital aggregation, systematic cross terms, quadratic risk charges and diversification benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_7c.hex_43.Def_actuarial_scrCovarianceTerm

namespace ActuarialValuation

theorem scrCovarianceTerm_zero_rho (a b : ℝ) : scrCovarianceTerm 0 a b = 0 := by sorry

end ActuarialValuation
