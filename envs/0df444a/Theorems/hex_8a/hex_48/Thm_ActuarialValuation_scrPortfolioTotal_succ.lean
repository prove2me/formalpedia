-- Prove2me | Theorems.hex_8a.hex_48.Thm_ActuarialValuation_scrPortfolioTotal_succ
-- name    : ActuarialValuation.scrPortfolioTotal_succ
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:18:19.026143+00:00
-- url     : https://prove2.me/theorems/8a4836b6-bddd-4eb3-bba2-69e657111199
-- title:
--   Finite-dimensional standard formula quadratic aggregation: scrPortfolioTotal_succ
-- statement:
--   An additional module adds its standalone amount to the undiversified sum. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   S_{n+1}=S_n+C_n
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. European Union (2009), Solvency II Directive 2009/138/EC, Article 104 and Annex IV, https://eur-lex.europa.eu/legal-content/EN/TXT/?uri=CELEX:32009L0138; Bank of England Prudential Regulation Authority (2024), Standard Formula Annexes, https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf. Parent topic: Correlation-based insurance capital aggregation, systematic cross terms, quadratic risk charges and diversification benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c9.hex_c0.Def_actuarial_scrPortfolioTotal

namespace ActuarialValuation

theorem scrPortfolioTotal_succ (c : ℕ → ℝ) (n : ℕ) : scrPortfolioTotal c (n+1) = scrPortfolioTotal c n + c n := by sorry

end ActuarialValuation
