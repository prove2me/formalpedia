-- Prove2me | Theorems.hex_c9.hex_7c.Thm_FinancialDerivatives_FD02_underpriced_claim_arbitrage
-- name    : FinancialDerivatives.FD02.underpriced_claim_arbitrage
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-27T00:14:38.016989+00:00
-- url     : https://prove2.me/theorems/c97c5ec6-0783-4313-b893-cbeaefb2a6e3
-- title:
--   Underpricing an attainable claim creates a static arbitrage
-- statement:
--   If the quote is below the hedge cost, buy the claim, short the hedge and invest the surplus. The resulting zero-cost payoff is strictly positive in both states.
--
--   A proof must use the exact published definitions and be accepted by the authoritative Prove2Me compiler.
-- source:
--   Original derived theorem based on Wilmott, Howison and Dewynne (1995), §3.2, pp. 33–34; https://doi.org/10.1017/CBO9780511812545.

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

/-- Underpricing an attainable claim creates a static arbitrage. -/
theorem underpriced_claim_arbitrage (m : TwoStateMarket) (H : Bool → ℝ) (p : ℝ) (hp : p < riskNeutralValue m H) :
  ¬ ClaimNoArbitrage m H p := by sorry

end FinancialDerivatives.FD02
