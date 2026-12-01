-- Prove2me | Theorems.hex_db.hex_00.Thm_VHC_Kem_kem_correct
-- name    : VHC.Kem.kem_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:50:38.788582+00:00
-- url     : https://prove2.me/theorems/db008ee1-b26e-560f-8024-cd3ee2637819
-- title:
--   Correctness of the Vertex-Cover-Member-Add to Kemeny-CCAC construction
-- statement:
--   For every Vertex-Cover-Member-Add instance $x$, $$\texttt{kemInst}(x) \in \text{Kemeny-CCAC} \iff x \in \text{Vertex-Cover-Member-Add}.$$ Adding at most $k$ candidates can make $\hat v'$ a Kemeny winner exactly when adding at most $k$ vertices can put $\hat v$ into a minimum vertex cover.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover, Narváez, Very Hard Electoral Control Problems, AAAI 2019, https://arxiv.org/abs/1811.05438, Appendix, Proof of Theorem 6 (Kemeny-CCAC is Σ2p-complete); McGarvey 1953; Hemaspaandra–Spakowski–Vogel 2005, Lemmas 4.2 and 4.8

import Definitions.hex_c4.hex_3d.Def_VHC_KemCCAC

namespace VHC.Kem

/-- Correctness of the Vertex-Cover-Member-Add → Kemeny-CCAC construction. -/
theorem kem_correct (x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ) :
    CCAC KemenyWinner (kemInst x) ↔ VCMemberAdd x := by sorry

end VHC.Kem
