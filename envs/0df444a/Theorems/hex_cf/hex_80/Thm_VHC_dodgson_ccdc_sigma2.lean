-- Prove2me | Theorems.hex_cf.hex_80.Thm_VHC_dodgson_ccdc_sigma2
-- name    : VHC.dodgson_ccdc_sigma2
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T04:09:47.065861+00:00
-- url     : https://prove2.me/theorems/cf801514-d715-5cd7-8181-e72e95e84ef6
-- title:
--   Dodgson control by candidate deletion belongs to Sigma2P
-- statement:
--   Guess a legal control action and a reordered profile making the preferred candidate a strict Condorcet winner. A challenger gives an alternative candidate and reordered profile. The Cook machine checks legality, election margins and exact adjacent-swap costs. Both certificates satisfy the polynomial bounds of the formal second-level class.
-- source:
--   Upper bound in the mission theorem VHC.dodgson_ccdc.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open CookPvsNP VHC

namespace VHC
theorem dodgson_ccdc_sigma2 : langOf (CCDC DodgsonWinner) ∈ BudgetCoreExchange.Sigma2P Sym := by sorry
end VHC
