-- Prove2me | Theorems.hex_a9.hex_e9.Thm_EPRPhase_claim_4_lemma_9
-- name    : EPRPhase.claim_4_lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:16.394523+00:00
-- url     : https://prove2.me/theorems/a9e92c16-b36d-57fd-a73e-ab35010d36fe
-- title:
--   Claim 4 (proof of Lemma 9) — the top eigenvalue of $M_{k,L}$ is simple with a positive eigenvector
-- statement:
--   Standing data of Appendix C.3: a real $a\ge4$, an integer $L\ge2$, the complete bipartite graph $K_{L,L-1}$ (left side of $L$, right side of $L-1$ vertices) and $M_{k,L}=aD(T_k(K_{L,L-1}))+A(T_k(K_{L,L-1}))$; $\lambda_1\ge\lambda_2\ge\cdots$ are eigenvalues with multiplicity. Claim 4. For $1\le k\le L-1$, the maximum eigenvalue of $M_{k,L}$ is simple (a simple root of the characteristic polynomial), with an eigenvector with all positive entries.
--
--   Differences from the source:
--   - generalization: a > 4 (C.3.2, the gadget term aXX − YY − ZZ) → a ≥ 4; reason: C.3.4–C.3.5 work "for any a ≥ 4"; the statement for a ≥ 4 specializes to a > 4
--   - reading: Claim 4 printed without a range of k → 1 ≤ k ≤ L − 1; reason: it continues Claim 3, whose range it inherits (for k = 0 the matrix is 1×1)
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 4 (proof of Lemma 9, Appendix C.3), p. 35

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase

/-- Claim 4 (arXiv:2604.13026v1, proof of Lemma 9, Appendix C.3.3, p. 35). The maximum eigenvalue
of `M_{k,L}` is simple, with an eigenvector with all positive entries.

**Formalization Note** Standing data of Appendix C.3 (pp. 34–41): the real `a ≥ 4` (C.3.4–C.3.5
"for any `a ≥ 4`"; C.3.2 builds the gadget for `a > 4`) and the integer `L ≥ 2`. `K_{L,L−1}` has left
side `Fin L` and right side `Fin (L − 1)`; `T_k` is the token graph of Definition 3 (p. 34);
`M_{k,L} = Mmat a L k = a·D + A`. `eigDesc A i` is the `(i+1)`-th largest eigenvalue of `A` with
multiplicity (roots of the characteristic polynomial in decreasing order), so `λ₁ = eigDesc A 0`,
`λ₂ = eigDesc A 1`. The claim continues Claim 3 and has its range `1 ≤ k ≤ L − 1`. "Simple":
the largest eigenvalue is a root of multiplicity one of the characteristic polynomial. -/
theorem claim_4_lemma_9 (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (hk1 : 1 ≤ k)
    (hk2 : k ≤ L - 1) :
    (Mmat a L k).charpoly.rootMultiplicity (eigDesc (Mmat a L k) 0) = 1 ∧
      ∃ v : TokV L k → ℝ, (∀ A, 0 < v A) ∧ Mmat a L k *ᵥ v = eigDesc (Mmat a L k) 0 • v := by sorry

end EPRPhase
