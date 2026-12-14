-- Prove2me | Theorems.hex_4f.hex_26.Thm_CryptoMiningMFG_const_rate_equilibrium
-- name    : CryptoMiningMFG.const_rate_equilibrium
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:54:42.295504+00:00
-- url     : https://prove2.me/theorems/4f26296d-a3e7-5498-bf7d-564bfcabe377
-- title:
--   Existence of the constant-rate CARA mining equilibrium
-- statement:
--   For every mining model with exponential utility and every probability law of initial wealth, the constant mean rate KMw/[c(1+M)²] is an equilibrium. The controls must realize the feedback for almost every clock path and time, and wealth-law consistency must hold for every time in the mining period. This is the existence conjunct of the published Proposition 3.1, with the same model and assumptions.
-- source:
--   Zongxi Li, A. Max Reppen and Ronnie Sircar, A Mean Field Games Model for Cryptocurrency Mining, arXiv:1912.01952v2, Proposition 3.1, equation (3.3), pp. 14–15. https://arxiv.org/pdf/1912.01952v2#page=14

import Mathlib
import Definitions.hex_16.hex_a1.Def_CryptoMiningMFG_IsEquilibrium

open MeasureTheory CryptoMiningMFG

theorem CryptoMiningMFG.const_rate_equilibrium (P : Model) (m0 : Measure ℝ) [IsProbabilityMeasure m0] :
    IsEquilibrium P m0 (fun _ => P.aStar) := by sorry
