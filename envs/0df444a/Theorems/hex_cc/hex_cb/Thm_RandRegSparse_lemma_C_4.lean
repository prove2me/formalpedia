-- Prove2me | Theorems.hex_cc.hex_cb.Thm_RandRegSparse_lemma_C_4
-- name    : RandRegSparse.lemma_C_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:38:56.169692+00:00
-- url     : https://prove2.me/theorems/cccbe055-4202-5318-aa52-0a37c329e9ca
-- title:
--   Lemma C.4 — two-sided bound on the expected number of odd components of $C_{n,K}[\mathrm{supp}(D)]$
-- statement:
--   Let $p\in(0,1)$, $q=1-p$, and $D\sim\mathcal D_p$. For any $K$ and $n$,
--   $$npq^K\Bigl(\frac{(1-q^K)^2}{2-q^K}-\exp\bigl(-(n-3K-2)pq^K/2\bigr)\Bigr)\le E[\mathrm{odd}(C_{n,K}[\mathrm{supp}(D)])]\le npq^K\Bigl(q^K+\frac{(1-q^K)^2}{2-q^K}+1\Bigr)+1.$$
--
--   Differences from the source: none.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Lemma C.4, p. 54

import Mathlib
import Definitions.hex_8e.hex_c4.Def_RandRegSparse_KChain
import Definitions.hex_b0.hex_e2.Def_SparseMatchingDesign_expectation

namespace RandRegSparse

/-- **Lemma C.4** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Lemma C.4, p. 54). For any `K` and `n`,
`npq^K((1 − q^K)²/(2 − q^K) − exp(−(n − 3K − 2)pq^K/2)) ≤ E[odd(C_{n,K}[supp(D)])]
 ≤ npq^K(q^K + (1 − q^K)²/(2 − q^K) + 1) + 1`.

**Formalization Note.** `D ∼ D_p` (transportation): `supp(D)` keeps each vertex independently with
probability `p`; the expectation is `SparseMatchingDesign.expectation n p`. `n − 3K − 2` is a real
number (it may be negative). Every `n, K ∈ ℕ`. -/
theorem lemma_C_4 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n K : ℕ) :
    n * p * (1 - p) ^ K * ((1 - (1 - p) ^ K) ^ 2 / (2 - (1 - p) ^ K) -
        Real.exp (-(((n : ℝ) - 3 * K - 2) * p * (1 - p) ^ K / 2))) ≤
        SparseMatchingDesign.expectation n p (fun S => (oddCount (kChain n K) S : ℝ)) ∧
      SparseMatchingDesign.expectation n p (fun S => (oddCount (kChain n K) S : ℝ)) ≤
        n * p * (1 - p) ^ K * ((1 - p) ^ K + (1 - (1 - p) ^ K) ^ 2 / (2 - (1 - p) ^ K) + 1) + 1 := by sorry

end RandRegSparse
