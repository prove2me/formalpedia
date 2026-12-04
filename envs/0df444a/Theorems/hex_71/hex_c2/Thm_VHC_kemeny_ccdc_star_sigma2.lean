-- Prove2me | Theorems.hex_71.hex_c2.Thm_VHC_kemeny_ccdc_star_sigma2
-- name    : VHC.kemeny_ccdc_star_sigma2
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T03:34:19.364845+00:00
-- url     : https://prove2.me/theorems/71c278bc-7513-58f6-8b20-0e303647f118
-- title:
--   Kemeny control by restricted candidate deletion belongs to Sigma2P
-- statement:
--   Guess a legal subset of deletable candidates and a ranking headed by the preferred candidate among the survivors. Universally quantify over survivor rankings and compare their exact Kemeny scores with a polynomial-time Cook verifier. The unary certificates obey the word bounds for the formal second-level class.
-- source:
--   Upper bound in the mission theorem VHC.kemeny_ccdc_star.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open CookPvsNP VHC

namespace VHC
theorem kemeny_ccdc_star_sigma2 : langOf (CCDCStar KemenyWinner) ∈ BudgetCoreExchange.Sigma2P Sym := by sorry
end VHC
