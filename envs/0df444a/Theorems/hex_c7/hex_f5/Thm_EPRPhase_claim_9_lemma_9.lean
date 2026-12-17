-- Prove2me | Theorems.hex_c7.hex_f5.Thm_EPRPhase_claim_9_lemma_9
-- name    : EPRPhase.claim_9_lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:46.761765+00:00
-- url     : https://prove2.me/theorems/c7f569f7-a8e8-5bd7-b4b7-b666bcbfcf27
-- title:
--   Claim 9 (proof of Lemma 9) — $\lambda_1(N_{k,L})\le aL(L-1)-\min\{(a-2)L+\tfrac12,(2a-3)L+\tfrac52-2a\}$ for $1\le k\le L-2$ (corrected: diagonal of $N_{k,L}$ is $a\,d_{j,k}$)
-- statement:
--   Standing data of Appendix C.3: a real $a\ge4$, an integer $L\ge2$, the complete bipartite graph $K_{L,L-1}$ (left side of $L$, right side of $L-1$ vertices) and $M_{k,L}=aD(T_k(K_{L,L-1}))+A(T_k(K_{L,L-1}))$; $\lambda_1\ge\lambda_2\ge\cdots$ are eigenvalues with multiplicity. $N_{k,L}$ is the $(k+1)\times(k+1)$ symmetric tridiagonal matrix with diagonal $d_j=a\big((k-j)(L-j)+j(L-1-(k-j))\big)$ and off-diagonal $\beta_j=\sqrt{(j+1)(j-k+L)(k-j)(L-j)}$, $0\le j\le k$. Claim 9. For all $1\le k\le L-2$, $\lambda_1(N_{k,L})\le aL(L-1)-\min\{(a-2)L+\tfrac12,\ (2a-3)L+(\tfrac52-2a)\}$.
--
--   Differences from the source:
--   - generalization: a > 4 (C.3.2, the gadget term aXX − YY − ZZ) → a ≥ 4; reason: C.3.4–C.3.5 work "for any a ≥ 4"; the statement for a ≥ 4 specializes to a > 4
--   - correction: diagonal of N_{k,L}: d_j := a d_{j,j} (p. 37) → d_j = a d_{j,k} = a((k − j)(L − j) + j(L − 1 − (k − j))); reason: index typo: N_{k,L} is the matrix of aD + A on W_k, whose diagonal is a times the degree d_{j,k} of Claim 6 (p. 36 computes D c_{j,k} = d_{j,k} c_{j,k}; the proof of this claim on p. 38 uses a((k−j)(L−j) + j(L−1−(k−j)))); with d_{j,j} the matrix is not the restriction of M_{k,L}
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 9 (proof of Lemma 9, Appendix C.3), p. 37

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase

/-- Claim 9 (arXiv:2604.13026v1, proof of Lemma 9, Appendix C.3.4, p. 37; corrected: diagonal of
`N_{k,L}` is `a·d_{j,k}`). For all `1 ≤ k ≤ L − 2`,
`λ₁(N_{k,L}) ≤ aL(L − 1) − min{(a − 2)L + 1/2, (2a − 3)L + (5/2 − 2a)}`.

**Formalization Note** Standing data of Appendix C.3 (pp. 34–41): the real `a ≥ 4` (C.3.4–C.3.5
"for any `a ≥ 4`"; C.3.2 builds the gadget for `a > 4`) and the integer `L ≥ 2`. `K_{L,L−1}` has left
side `Fin L` and right side `Fin (L − 1)`; `T_k` is the token graph of Definition 3 (p. 34);
`M_{k,L} = Mmat a L k = a·D + A`. `eigDesc A i` is the `(i+1)`-th largest eigenvalue of `A` with
multiplicity (roots of the characteristic polynomial in decreasing order), so `λ₁ = eigDesc A 0`,
`λ₂ = eigDesc A 1`. `N_{k,L} = Nmat a L k` is the `(k+1) × (k+1)` symmetric tridiagonal matrix with
diagonal `d_j = a((k − j)(L − j) + j(L − 1 − (k − j)))` and off-diagonal
`β_j = √((j+1)(j−k+L)(k−j)(L−j))`. p. 37 prints `d_j := a d_{j,j}`; the diagonal of `aD + A` on
`W_k` is `a` times the degree `d_{j,k}` of Claim 6 (p. 36, and the proof of this claim on p. 38 uses
`a((k−j)(L−j) + j(L−1−(k−j)))`), so `d_j = a·d_{j,k}` is formalized. The range `1 ≤ k ≤ L − 2` forces
`L ≥ 3`. -/
theorem claim_9_lemma_9 (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (hk1 : 1 ≤ k)
    (hk2 : k ≤ L - 2) :
    eigDesc (Nmat a L k) 0 ≤
      a * L * ((L : ℝ) - 1) - min ((a - 2) * L + 1 / 2) ((2 * a - 3) * L + (5 / 2 - 2 * a)) := by sorry

end EPRPhase
