-- Prove2me | Theorems.hex_50.hex_30.Thm_FinancialDerivatives_FD02_claim_noArbitrage_iff_riskNeutralPrice
-- name    : FinancialDerivatives.FD02.claim_noArbitrage_iff_riskNeutralPrice
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-27T00:14:54.680834+00:00
-- url     : https://prove2.me/theorems/50307e16-2a5e-4718-9c5d-d1a56863574e
-- title:
--   An attainable claim has exactly one arbitrage-free quoted price
-- statement:
--   In a strictly arbitrage-free complete two-state market, allowing trade in a claim preserves the no-arbitrage condition exactly at its replicating price, which equals discounted risk-neutral expectation.
--
--   A proof must use the exact published definitions and be accepted by the authoritative Prove2Me compiler.
-- source:
--   Original derived theorem based on Wilmott, Howison and Dewynne (1995), §§3.2,10.1–10.3, pp. 33–34 and 180–187; https://doi.org/10.1017/CBO9780511812545.

import Mathlib.Data.Real.Basic
import Definitions.hex_53.hex_94.Def_fd02_TwoStateMarket
import Definitions.hex_5d.hex_1d.Def_fd02_Trade
import Definitions.hex_0e.hex_f0.Def_fd02_terminalPayoff
import Definitions.hex_5c.hex_5a.Def_fd02_Replicates
import Definitions.hex_a0.hex_80.Def_fd02_replicatingTrade
import Definitions.hex_3d.hex_39.Def_fd02_initialCost
import Definitions.hex_00.hex_ab.Def_fd02_riskNeutralUp
import Definitions.hex_06.hex_6d.Def_fd02_riskNeutralValue
import Definitions.hex_51.hex_1d.Def_fd02_NoArbitrage
import Definitions.hex_2b.hex_87.Def_fd02_ClaimNoArbitrage

namespace FinancialDerivatives.FD02

/-- An attainable claim has exactly one arbitrage-free quoted price. -/
theorem claim_noArbitrage_iff_riskNeutralPrice (m : TwoStateMarket) (hNA : NoArbitrage m) (H : Bool → ℝ) (p : ℝ) :
  ClaimNoArbitrage m H p ↔ p = riskNeutralValue m H := by sorry

end FinancialDerivatives.FD02
