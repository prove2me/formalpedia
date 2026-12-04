-- Prove2me | Theorems.hex_54.hex_b0.Thm_VHC_dodgson_ccac
-- name    : VHC.dodgson_ccac
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T17:38:55.319435+00:00
-- url     : https://prove2.me/theorems/54b0bb19-e4f3-51b7-98ab-92faed3816cf
-- title:
--   Dodgson-CCAC is $\Sigma_2^p$-complete
-- statement:
--   Constructive control by adding at most $k$ candidates from an unregistered pool so that $p$ becomes a Dodgson winner, with votes ranking all registered and unregistered candidates. This problem is in $\Sigma_2^p$ (in $\exists\forall$ form, Cook machine model) and QSAT$_2$ reduces to it in polynomial time; its language consists of the unary codes of yes-instances.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC
theorem dodgson_ccac : Sigma2PQ (CCAC DodgsonWinner) := by sorry
end VHC
