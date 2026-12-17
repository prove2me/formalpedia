-- Prove2me | Theorems.hex_4e.hex_75.Thm_AdvFaultPCP_claim_3_9
-- name    : AdvFaultPCP.claim_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:30.646221+00:00
-- url     : https://prove2.me/theorems/4e75e86a-97f1-5c2b-9ce5-6bcc85a43656
-- title:
--   Claim 3.9: S^λ_i[F](E) ⊆ S^{λ/2}_i(E) ∪ [F′]_{λ/2}
-- statement:
--   For $\lambda>0$, $E\subseteq[n]^u$, $F\subseteq[n]^u$ and $i\in\{1,\dots,u\}$, $S^\lambda_i[F](E)\subseteq S^{\lambda/2}_i(E)\cup[F']_{\lambda/2}$, where $F'$ is the union of all columns (in every direction) meeting $F$.
--
--   Differences from the source:
--   - generalization: F = the set of dits in the support of the fault of the proof of Lemma 3.5 → F any subset of [n]^u; reason: the claim does not use any property of F; it specializes to the paper's F
--   - encoding: directions 1, …, u → directions 0, …, u−1 (Fin u); reason: 0-based index
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 3.9 (proof of Lemma 3.5), p. 27

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_b4.hex_5d.Def_AdvFaultPCP_Closure

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 3.9 (proof of Lemma 3.5; arXiv:2608.16860v1, p. 27). For `λ > 0`, `E ⊆ [n]^u`, any
`F ⊆ [n]^u` (in the proof, the set of dits in the support of the fault) and `i ∈ {1, …, u}`,
`S^λ_i[F](E) ⊆ S^{λ/2}_i(E) ∪ [F']_{λ/2}`, where `F'` is the union of all columns meeting `F`. -/
theorem claim_3_9 (u n : ℕ) (lam : ℝ) (hlam : 0 < lam) (E Fs : Finset (Fin u → Fin n)) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ u) :
    Sset lam Fs E i ⊆ Sset (lam / 2) ∅ E i ∪ lamClosure (lam / 2) (colNbhd Fs) := by sorry

end AdvFaultPCP
