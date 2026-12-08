-- Prove2me | Theorems.hex_c1.hex_ef.Thm_QAdviceGoodCodes_corollary_4_17
-- name    : QAdviceGoodCodes.corollary_4_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:39.576656+00:00
-- url     : https://prove2.me/theorems/c1ef05e7-fa0f-599f-88db-30e7b5f17ede
-- title:
--   Corollary 4.17 (p. 11): the formal-derivative code is (ℓ, 2ℓ)-list recoverable for ℓ ≤ 2^λ
-- statement:
--   There is $\lambda_0$ such that for every $\lambda\ge\lambda_0$, every prime $q$ with $\lambda^5<q\le2\lambda^5$, $k=\lambda^3$ and $s=\lambda$, the code
--   $$C'_\lambda=\{((f^{[0]}(y),\dots,f^{[s-1]}(y)))_{y\in\mathbb F_q}:f\in\mathbb F_q[X],\ \deg f<k\}\subseteq(\mathbb F_q^s)^q,$$
--   $f^{[j]}$ the $j$-th formal derivative, is $(\ell,2\ell)$-list recoverable for every real $\ell\le2^\lambda$.
--
--   Differences from the source:
--   - generalization: ℓ ≤ 2^λ (Definition 4.14 bounds the average list size by ℓ) → every real ℓ ≤ 2^λ, with list-size bound 2ℓ; reason: the average (1/q)Σ|S_i| is a real number and the proof of Lemma 6.6 applies the corollary with ℓ/2; integer ℓ is a special case
--   - reading: "for each λ, let q be any prime with λ^5 < q ≤ 2λ^5 … then, for sufficiently large λ" → ∃ λ₀ ∀ λ ≥ λ₀ ∀ prime q ∈ (λ^5, 2λ^5]; reason: the threshold of the proof (A > q/2) depends only on λ
-- source:
--   arXiv:2602.09385v2, Corollary 4.17, p. 11

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Corollary 4.17** (arXiv:2602.09385v2, p. 11). For `k = λ³`, `s = λ` and any prime `q` with
`λ^5 < q ≤ 2λ^5`, the formal-derivative code
`C′_λ = {((f^{[0]}(y), …, f^{[s−1]}(y)))_{y ∈ F_q} : deg f < k} ⊆ (F_q^s)^q` is, for sufficiently
large `λ`, `(ℓ, 2ℓ)`-list recoverable for every `ℓ ≤ 2^s = 2^λ`. -/
theorem corollary_4_17 :
    ∃ lam0 : ℕ, ∀ lam : ℕ, lam0 ≤ lam → ∀ (q : ℕ) [Fact q.Prime], lam ^ 5 < q → q ≤ 2 * lam ^ 5 →
      ∀ ℓ : ℝ, ℓ ≤ (2 : ℝ) ^ lam →
        IsListRecoverable (formalCode lam (ZMod q) (lam ^ 3)) ℓ (2 * ℓ) := by sorry

end QAdviceGoodCodes
