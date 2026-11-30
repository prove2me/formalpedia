-- Prove2me | Theorems.hex_cb.hex_23.Thm_FinancialDerivatives_FD02_overpriced_claim_arbitrage
-- name    : FinancialDerivatives.FD02.overpriced_claim_arbitrage
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-27T00:14:21.415192+00:00
-- url     : https://prove2.me/theorems/cb23f0fe-ef78-4352-86dd-7bc208000abe
-- title:
--   Overpricing an attainable claim creates a static arbitrage
-- statement:
--   If the quoted claim price exceeds the hedge cost, short the claim, buy the hedge and invest the difference. The resulting trade costs zero and earns a positive bank payoff in both states.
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

/-- Overpricing an attainable claim creates a static arbitrage. -/
theorem overpriced_claim_arbitrage (m : TwoStateMarket) (H : Bool → ℝ) (p : ℝ) (hp : riskNeutralValue m H < p) :
  ¬ ClaimNoArbitrage m H p := by sorry

end FinancialDerivatives.FD02
