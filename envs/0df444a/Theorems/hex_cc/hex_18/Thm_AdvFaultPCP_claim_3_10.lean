-- Prove2me | Theorems.hex_cc.hex_18.Thm_AdvFaultPCP_claim_3_10
-- name    : AdvFaultPCP.claim_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:26.587016+00:00
-- url     : https://prove2.me/theorems/cc18db41-0354-5caa-a3c9-70b6e344a8cb
-- title:
--   Claim 3.10: a set of size < λ^u disappears after u fault-free rounds, S^λ_u(E) = ∅
-- statement:
--   For $\lambda>0$ and $E\subseteq[n]^u$ with $|E|<\lambda^u$, $S^\lambda_u(E)=\emptyset$.
--
--   Differences from the source:
--   - encoding: directions 1, …, u → directions 0, …, u−1 (Fin u); reason: 0-based index; the sets S_i are the same
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 3.10 (proof of Lemma 3.5), p. 28

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_b4.hex_5d.Def_AdvFaultPCP_Closure

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 3.10 (proof of Lemma 3.5; arXiv:2608.16860v1, p. 28). For `λ > 0` and
`E ⊆ [n]^u` of size `|E| < λ^u`, `S^λ_u(E) = ∅`. -/
theorem claim_3_10 (u n : ℕ) (lam : ℝ) (hlam : 0 < lam) (E : Finset (Fin u → Fin n))
    (hE : (E.card : ℝ) < lam ^ u) : Sset lam ∅ E u = ∅ := by sorry

end AdvFaultPCP
