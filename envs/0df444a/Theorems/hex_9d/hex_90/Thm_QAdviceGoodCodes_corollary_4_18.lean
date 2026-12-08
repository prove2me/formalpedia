-- Prove2me | Theorems.hex_9d.hex_90.Thm_QAdviceGoodCodes_corollary_4_18
-- name    : QAdviceGoodCodes.corollary_4_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:45.325886+00:00
-- url     : https://prove2.me/theorems/9d90bca0-d1a7-5ca8-8271-ad60bc17d32a
-- title:
--   Corollary 4.18 (p. 12): the multiplicity code C_λ is (ℓ, 2ℓ)-list recoverable for ℓ ≤ 2^λ
-- statement:
--   There is $\lambda_0$ such that for every $\lambda\ge\lambda_0$ and every prime $q$ with $\lambda^5<q\le2\lambda^5$, the multiplicity code $C_\lambda=\mathrm{Mult}_{\lambda,\mathbb F_q,\lambda^3}=\mathrm{Mult}_{\lambda,\mathbb F_q}(1,\dots,q;\lambda^3)\subseteq(\mathbb F_q^\lambda)^q$ is $(\ell,2\ell)$-list recoverable for every real $\ell\le2^\lambda$.
--
--   Differences from the source:
--   - generalization: ℓ ≤ 2^λ (Definition 4.14 bounds the average list size by ℓ) → every real ℓ ≤ 2^λ, with list-size bound 2ℓ; reason: the average (1/q)Σ|S_i| is a real number and the proof of Lemma 6.6 applies the corollary with ℓ/2; integer ℓ is a special case
--   - reading: "for each λ, let q be any prime with λ^5 < q ≤ 2λ^5 … then, for sufficiently large λ" → ∃ λ₀ ∀ λ ≥ λ₀ ∀ prime q ∈ (λ^5, 2λ^5]; reason: the threshold of the proof (A > q/2) depends only on λ
-- source:
--   arXiv:2602.09385v2, Corollary 4.18, p. 12

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Corollary 4.18** (arXiv:2602.09385v2, p. 12). For `k = λ³`, `s = λ` and any prime `q` with
`λ^5 < q ≤ 2λ^5`, the multiplicity code `C_λ = Mult_{s,F_q,k}` is, for sufficiently large `λ`,
`(ℓ, 2ℓ)`-list recoverable for all `ℓ ≤ 2^λ`. -/
theorem corollary_4_18 :
    ∃ lam0 : ℕ, ∀ lam : ℕ, lam0 ≤ lam → ∀ (q : ℕ) [Fact q.Prime], lam ^ 5 < q → q ≤ 2 * lam ^ 5 →
      ∀ ℓ : ℝ, ℓ ≤ (2 : ℝ) ^ lam → IsListRecoverable (multCodeQ q lam) ℓ (2 * ℓ) := by sorry

end QAdviceGoodCodes
