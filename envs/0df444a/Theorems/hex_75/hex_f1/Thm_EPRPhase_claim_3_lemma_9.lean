-- Prove2me | Theorems.hex_75.hex_f1.Thm_EPRPhase_claim_3_lemma_9
-- name    : EPRPhase.claim_3_lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:16.387946+00:00
-- url     : https://prove2.me/theorems/75f1d3b0-88d1-5473-a14f-36234b6e13d6
-- title:
--   Claim 3 (proof of Lemma 9) — $M_{k,L}$ is non-negative, irreducible and primitive for $1\le k\le L-1$
-- statement:
--   Standing data of Appendix C.3: a real $a\ge4$, an integer $L\ge2$, the complete bipartite graph $K_{L,L-1}$ (left side of $L$, right side of $L-1$ vertices) and $M_{k,L}=aD(T_k(K_{L,L-1}))+A(T_k(K_{L,L-1}))$; $\lambda_1\ge\lambda_2\ge\cdots$ are eigenvalues with multiplicity. Claim 3. For any $1\le k\le L-1$, $M_{k,L}$ is non-negative, irreducible (for all vertices $A,B$ some power has a positive $(A,B)$ entry) and primitive (some power is entrywise positive).
--
--   Differences from the source:
--   - generalization: a > 4 (C.3.2, the gadget term aXX − YY − ZZ) → a ≥ 4; reason: C.3.4–C.3.5 work "for any a ≥ 4"; the statement for a ≥ 4 specializes to a > 4
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 3 (proof of Lemma 9, Appendix C.3), p. 35

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase

/-- Claim 3 (arXiv:2604.13026v1, proof of Lemma 9, Appendix C.3.3, p. 35). For any
`1 ≤ k ≤ L − 1`, `M_{k,L}` is non-negative, irreducible, and primitive.

**Formalization Note** Standing data of Appendix C.3 (pp. 34–41): the real `a ≥ 4` (C.3.4–C.3.5
"for any `a ≥ 4`"; C.3.2 builds the gadget for `a > 4`) and the integer `L ≥ 2`. `K_{L,L−1}` has left
side `Fin L` and right side `Fin (L − 1)`; `T_k` is the token graph of Definition 3 (p. 34);
`M_{k,L} = Mmat a L k = a·D + A`. `eigDesc A i` is the `(i+1)`-th largest eigenvalue of `A` with
multiplicity (roots of the characteristic polynomial in decreasing order), so `λ₁ = eigDesc A 0`,
`λ₂ = eigDesc A 1`. Irreducible: for all `A, B` some power `M^m` has a positive `(A, B)`
entry; primitive: some power has all entries positive (`IsIrreducibleMat`, `IsPrimitiveMat`). -/
theorem claim_3_lemma_9 (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (hk1 : 1 ≤ k)
    (hk2 : k ≤ L - 1) :
    (∀ A B, 0 ≤ Mmat a L k A B) ∧ IsIrreducibleMat (Mmat a L k) ∧
      IsPrimitiveMat (Mmat a L k) := by sorry

end EPRPhase
