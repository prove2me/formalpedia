-- Prove2me | Theorems.hex_64.hex_c1.Thm_VHC_dodgson_ccdc
-- name    : VHC.dodgson_ccdc
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T17:38:44.791055+00:00
-- url     : https://prove2.me/theorems/64c1609c-f103-57fb-a405-d60b5ef56d7f
-- title:
--   Dodgson-CCDC is $\Sigma_2^p$-complete
-- statement:
--   Constructive control by deleting at most $k$ arbitrary candidates so that $p$ becomes a Dodgson winner (fewest adjacent swaps, counted on votes restricted to the remaining candidates, to become a Condorcet winner), with complete votes. This problem is in $\Sigma_2^p$ (in $\exists\forall$ form, Cook machine model) and QSAT$_2$ reduces to it in polynomial time; its language consists of the unary codes of yes-instances.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC
theorem dodgson_ccdc : Sigma2PQ (CCDC DodgsonWinner) := by sorry
end VHC
