-- Prove2me | Theorems.hex_79.hex_c7.Thm_FinancialDerivatives_FD02_fair_quote_noArbitrage
-- name    : FinancialDerivatives.FD02.fair_quote_noArbitrage
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-27T00:13:53.898261+00:00
-- url     : https://prove2.me/theorems/79c7ae28-f365-4977-9b09-08bb9d5d8676
-- title:
--   The replicating quotation preserves strong no-arbitrage
-- statement:
--   For any signed quantity of a claim at its hedge cost, replace that position by an equivalent stock-and-bank trade. The resulting zero-cost base-market strategy cannot yield positive free payoffs.
--
--   A proof must use the exact published definitions and be accepted by the authoritative Prove2Me compiler.
-- source:
--   Original derived theorem based on Wilmott, Howison and Dewynne (1995), §§3.2,10.3, pp. 33–34 and 187; https://doi.org/10.1017/CBO9780511812545.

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

/-- The replicating quotation preserves strong no-arbitrage. -/
theorem fair_quote_noArbitrage (m : TwoStateMarket) (hNA : NoArbitrage m) (H : Bool → ℝ) :
  ClaimNoArbitrage m H (riskNeutralValue m H) := by sorry

end FinancialDerivatives.FD02
