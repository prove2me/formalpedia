-- Prove2me | Theorems.hex_5e.hex_1a.Thm_EPRPhase_claim_6_lemma_9
-- name    : EPRPhase.claim_6_lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:23.089754+00:00
-- url     : https://prove2.me/theorems/5e1a1bf0-a0b3-567d-9d3e-0945fb0970b0
-- title:
--   Claim 6 (proof of Lemma 9) — neighbour counts and degree $d_{j,k}$ in $T_k(K_{L,L-1})$
-- statement:
--   Let $L\ge2$, $0\le j\le k\le L-1$ and $T_k(K_{L,L-1})$ the $k$-th token graph. Claim 6. Every vertex $v$ in $C_{j,k}$ is connected to exactly $(k-j)(L-j)$ vertices in $C_{j+1,k}$ and exactly $j(L-1-(k-j))$ vertices in $C_{j-1,k}$; its degree is $d_{j,k}=(k-j)(L-j)+j(L-1-(k-j))$.
--
--   Differences from the source:
--   - encoding: vertices in C_{j−1,k} → neighbours w with leftCount w + 1 = j; reason: avoids natural-number subtraction at j = 0, where C_{−1,k} is empty
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 6 (proof of Lemma 9, Appendix C.3), p. 35

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase

open Classical in
/-- Claim 6 (arXiv:2604.13026v1, proof of Lemma 9, Appendix C.3.3, p. 35). Every vertex `v` in
`C_{j,k}` is connected to exactly `(k − j)(L − j)` vertices in `C_{j+1,k}` and exactly
`j(L − 1 − (k − j))` vertices in `C_{j−1,k}`. Thus, its degree is
`d_{j,k} = (k − j)(L − j) + j(L − 1 − (k − j))`.

**Formalization Note** `T_k(K_{L,L−1})` is `tokenGraph (KLL L) k` (Definition 3, p. 34); `v ∈ C_{j,k}`
means `leftCount v = j`. "In `C_{j+1,k}`" is `leftCount w = j + 1` and "in `C_{j−1,k}`" is
`leftCount w + 1 = j` (no natural-number subtraction; for `j = 0` the part is empty). The range is
`L ≥ 2`, `0 ≤ j ≤ k ≤ L − 1`, so `L − 1 − (k − j)` involves no truncation. -/
theorem claim_6_lemma_9 (L k j : ℕ) (hL : 2 ≤ L) (hk : k ≤ L - 1) (hj : j ≤ k) (v : TokV L k)
    (hv : leftCount v = j) :
    (((tokenGraph (KLL L) k).neighborFinset v).filter fun w => leftCount w = j + 1).card =
        (k - j) * (L - j) ∧
      (((tokenGraph (KLL L) k).neighborFinset v).filter fun w => leftCount w + 1 = j).card =
        j * (L - 1 - (k - j)) ∧
      (tokenGraph (KLL L) k).degree v = (k - j) * (L - j) + j * (L - 1 - (k - j)) := by sorry

end EPRPhase
