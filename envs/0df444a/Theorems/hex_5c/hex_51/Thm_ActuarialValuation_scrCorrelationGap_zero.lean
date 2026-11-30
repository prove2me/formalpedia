-- Prove2me | Theorems.hex_5c.hex_51.Thm_ActuarialValuation_scrCorrelationGap_zero
-- name    : ActuarialValuation.scrCorrelationGap_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:15:38.349367+00:00
-- url     : https://prove2.me/theorems/5c51c7b5-411e-440e-8613-a6970f925039
-- title:
--   Diversification gains and pairwise correlation bounds: scrCorrelationGap_zero
-- statement:
--   No diversification is available at unit correlation. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   g(1)=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. European Union (2009), Solvency II Directive 2009/138/EC, Article 104 and Annex IV, https://eur-lex.europa.eu/legal-content/EN/TXT/?uri=CELEX:32009L0138; Bank of England Prudential Regulation Authority (2024), Standard Formula Annexes, https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf. Parent topic: Correlation-based insurance capital aggregation, systematic cross terms, quadratic risk charges and diversification benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_51.hex_fc.Def_actuarial_scrCorrelationGap

namespace ActuarialValuation

theorem scrCorrelationGap_zero  : scrCorrelationGap 1 = 0 := by sorry

end ActuarialValuation
