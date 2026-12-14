-- Prove2me | Theorems.hex_b7.hex_c0.Thm_EPRPhase_claim_8_lemma_9
-- name    : EPRPhase.claim_8_lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:16.304756+00:00
-- url     : https://prove2.me/theorems/b7c02c38-d116-5dc2-a06a-479d9e51dbcc
-- title:
--   Claim 8 (proof of Lemma 9) — $\lambda_1(\tilde M_L)\ge aL(L-1)$
-- statement:
--   Standing data of Appendix C.3: a real $a\ge4$, an integer $L\ge2$, the complete bipartite graph $K_{L,L-1}$ (left side of $L$, right side of $L-1$ vertices) and $M_{k,L}=aD(T_k(K_{L,L-1}))+A(T_k(K_{L,L-1}))$; $\lambda_1\ge\lambda_2\ge\cdots$ are eigenvalues with multiplicity. $\tilde M_L$ is the block-diagonal matrix with blocks $M_{k,L}$, $0\le k\le L-1$. Claim 8. $\lambda_1(\tilde M_L)\ge aL(L-1)$.
--
--   Differences from the source:
--   - generalization: a > 4 (C.3.2, the gadget term aXX − YY − ZZ) → a ≥ 4; reason: C.3.4–C.3.5 work "for any a ≥ 4"; the statement for a ≥ 4 specializes to a > 4
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 8 (proof of Lemma 9, Appendix C.3), p. 37

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase

/-- Claim 8 (arXiv:2604.13026v1, proof of Lemma 9, Appendix C.3.4, p. 37). `λ₁(M̃_L) ≥ aL(L − 1)`.

**Formalization Note** Standing data of Appendix C.3 (pp. 34–41): the real `a ≥ 4` (C.3.4–C.3.5
"for any `a ≥ 4`"; C.3.2 builds the gadget for `a > 4`) and the integer `L ≥ 2`. `K_{L,L−1}` has left
side `Fin L` and right side `Fin (L − 1)`; `T_k` is the token graph of Definition 3 (p. 34);
`M_{k,L} = Mmat a L k = a·D + A`. `eigDesc A i` is the `(i+1)`-th largest eigenvalue of `A` with
multiplicity (roots of the characteristic polynomial in decreasing order), so `λ₁ = eigDesc A 0`,
`λ₂ = eigDesc A 1`. `M̃_L = Mtilde a L` is the block-diagonal matrix with blocks `M_{k,L}`,
`0 ≤ k ≤ L − 1`. -/
theorem claim_8_lemma_9 (a : ℝ) (ha : 4 ≤ a) (L : ℕ) (hL : 2 ≤ L) :
    a * L * ((L : ℝ) - 1) ≤ eigDesc (Mtilde a L) 0 := by sorry

end EPRPhase
