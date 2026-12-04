-- Prove2me | Theorems.hex_bb.hex_6c.Thm_VHC_kemeny_ccdc_star
-- name    : VHC.kemeny_ccdc_star
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T17:38:56.247066+00:00
-- url     : https://prove2.me/theorems/bb6c96c7-6b5a-5767-be0c-3f7644584aab
-- title:
--   Kemeny-CCDC$^*$ is $\Sigma_2^p$-complete
-- statement:
--   Constructive control by deleting candidates from a designated set $D\subseteq C$ (at most $k$ of them) so that $p$ becomes a Kemeny winner, with complete votes. This problem is in $\Sigma_2^p$ (in $\exists\forall$ form, Cook machine model) and QSAT$_2$ reduces to it in polynomial time; its language consists of the unary codes of yes-instances.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC
theorem kemeny_ccdc_star : Sigma2PQ (CCDCStar KemenyWinner) := by sorry
end VHC
