-- Prove2me | Theorems.hex_af.hex_a9.Thm_VHC_KemP_kp_correct
-- name    : VHC.KemP.kp_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:14:31.219809+00:00
-- url     : https://prove2.me/theorems/afa90c05-9622-5b11-811c-ad07081cef4f
-- title:
--   Correctness of the Vertex-Cover-Member-Add to Kemeny$'$-CCAV construction
-- statement:
--   For every Vertex-Cover-Member-Add instance $x$, $$\texttt{kpInst}(x) \in \text{Kemeny}'\text{-CCAV} \iff x \in \text{Vertex-Cover-Member-Add}.$$
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover, Narváez, Very Hard Electoral Control Problems, AAAI 2019, https://arxiv.org/abs/1811.05438, Section 3 (Theorem 7) and Appendix (Feedback-Arc-Set-Member-Add-Arcs, proof of Theorem 7); Hemaspaandra–Spakowski–Vogel 2005, Lemma 4.8

import Definitions.hex_a9.hex_b5.Def_VHC_KemPCCAV

namespace VHC.KemP

/-- Correctness of the Vertex-Cover-Member-Add → Kemeny′-CCAV construction. -/
theorem kp_correct (x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ) :
    CCAV false KemenyWinner (kpInst x) ↔ VCMemberAdd x := by sorry

end VHC.KemP
