-- Prove2me | Theorems.hex_d9.hex_08.Thm_VHC_main
-- name    : VHC.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T17:38:50.426671+00:00
-- url     : https://prove2.me/theorems/d9084c2b-127a-5bc7-b68d-2e9f10db1292
-- title:
--   Kemeny, Young and Dodgson control is $\Sigma_2^p$-complete
-- statement:
--   Each of Kemeny-CCDC$^*$, Kemeny-CCAC, Kemeny$'$-CCAV, Young-CCDV, Young-CCAV, Dodgson-CCDC and Dodgson-CCAC is in $\Sigma_2^p$ and is QSAT$_2$-hard under polynomial-time many-one reductions. Since QSAT$_2$ is $\Sigma_2^p$-complete, all seven control problems are $\Sigma_2^p$-complete.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC
theorem main : 
    Sigma2PQ (CCDCStar KemenyWinner) ∧
    Sigma2PQ (CCAC KemenyWinner) ∧
    Sigma2PQ (CCAV false KemenyWinner) ∧
    Sigma2PQ (CCDV YoungWinner) ∧
    Sigma2PQ (CCAV true YoungWinner) ∧
    Sigma2PQ (CCDC DodgsonWinner) ∧
    Sigma2PQ (CCAC DodgsonWinner) := by sorry
end VHC
