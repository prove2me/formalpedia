-- Prove2me | Theorems.hex_67.hex_e6.Thm_VHC_dodgson_ccac_sigma2
-- name    : VHC.dodgson_ccac_sigma2
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T04:04:54.479589+00:00
-- url     : https://prove2.me/theorems/67e66022-8c7a-5e1a-819d-c3c3810f48ea
-- title:
--   Dodgson control by candidate addition belongs to Sigma2P
-- statement:
--   Guess a legal control action and a reordered profile making the preferred candidate a strict Condorcet winner. A challenger gives an alternative candidate and reordered profile. The Cook machine checks legality, election margins and exact adjacent-swap costs. Both certificates satisfy the polynomial bounds of the formal second-level class.
-- source:
--   Upper bound in the mission theorem VHC.dodgson_ccac.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open CookPvsNP VHC

namespace VHC
theorem dodgson_ccac_sigma2 : langOf (CCAC DodgsonWinner) ∈ BudgetCoreExchange.Sigma2P Sym := by sorry
end VHC
