-- Prove2me | Theorems.hex_96.hex_7c.Thm_EPRPhase_claim_10_lemma_9
-- name    : EPRPhase.claim_10_lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:38.583647+00:00
-- url     : https://prove2.me/theorems/967c1464-06e7-5195-a948-30fc738693c3
-- title:
--   Claim 10 (proof of Lemma 9) — $\lambda_2(M_{L-1,L})\le aL(L-1)-\min\{(4a-5)L-10a+\tfrac{21}2,(a-2)L-a+\tfrac32,3-3a+2(a-1)L\}$
-- statement:
--   Standing data of Appendix C.3: a real $a\ge4$, an integer $L\ge2$, the complete bipartite graph $K_{L,L-1}$ (left side of $L$, right side of $L-1$ vertices) and $M_{k,L}=aD(T_k(K_{L,L-1}))+A(T_k(K_{L,L-1}))$; $\lambda_1\ge\lambda_2\ge\cdots$ are eigenvalues with multiplicity. Claim 10. $\lambda_2(M_{L-1,L})\le aL(L-1)-\min\{(4a-5)L-10a+\tfrac{21}2,\ (a-2)L-a+\tfrac32,\ 3-3a+2(a-1)L\}$.
--
--   Differences from the source:
--   - generalization: a > 4 (C.3.2, the gadget term aXX − YY − ZZ) → a ≥ 4; reason: C.3.4–C.3.5 work "for any a ≥ 4"; the statement for a ≥ 4 specializes to a > 4
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 10 (proof of Lemma 9, Appendix C.3), p. 38

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase

/-- Claim 10 (arXiv:2604.13026v1, proof of Lemma 9, Appendix C.3.4, p. 38).
`λ₂(M_{L−1,L}) ≤ aL(L − 1) − min{(4a − 5)L − 10a + 21/2, (a − 2)L − a + 3/2, 3 − 3a + 2(a − 1)L}`.

**Formalization Note** Standing data of Appendix C.3 (pp. 34–41): the real `a ≥ 4` (C.3.4–C.3.5
"for any `a ≥ 4`"; C.3.2 builds the gadget for `a > 4`) and the integer `L ≥ 2`. `K_{L,L−1}` has left
side `Fin L` and right side `Fin (L − 1)`; `T_k` is the token graph of Definition 3 (p. 34);
`M_{k,L} = Mmat a L k = a·D + A`. `eigDesc A i` is the `(i+1)`-th largest eigenvalue of `A` with
multiplicity (roots of the characteristic polynomial in decreasing order), so `λ₁ = eigDesc A 0`,
`λ₂ = eigDesc A 1`. `λ₂` is the second-largest eigenvalue counted with multiplicity. -/
theorem claim_10_lemma_9 (a : ℝ) (ha : 4 ≤ a) (L : ℕ) (hL : 2 ≤ L) :
    eigDesc (Mmat a L (L - 1)) 1 ≤
      a * L * ((L : ℝ) - 1) - min ((4 * a - 5) * L - 10 * a + 21 / 2)
        (min ((a - 2) * L - a + 3 / 2) (3 - 3 * a + 2 * (a - 1) * L)) := by sorry

end EPRPhase
