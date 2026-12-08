-- Prove2me | Theorems.hex_6c.hex_40.Thm_ProductStateApprox_corollary_20
-- name    : ProductStateApprox.corollary_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:21.562575+00:00
-- url     : https://prove2.me/theorems/6c406500-7956-55da-951a-16edc4ea7cca
-- title:
--   Corollary 20 (Derandomized Self-Decoupling) — some $k'<k$ distinct sites achieve $\frac1k\mathbb E_{i\sim\mu}I(X_i:X_{-i})$
-- statement:
--   Let $X_1,\dots,X_n$ be finite-valued random variables with joint law $p$, $\mu$ a distribution on $[n]$ and $0<k<|\operatorname{supp}\mu|$. Then there are $k'<k$ and distinct $c_1,\dots,c_{k'}\in[n]$ with
--   $$\mathop{\mathbb E}_{(a,b)\sim\mu^{\wedge2},\ a,b\notin\{c_1,\dots,c_{k'}\}}I(X_a:X_b|X_{c_1},\dots,X_{c_{k'}})\le\frac1k\mathop{\mathbb E}_{i\sim\mu}I(X_i:X_{-i}),$$
--   where the left side is the law $\mu^{\wedge2}$ conditioned on $a,b\notin\{c\}$ (weights $\mu(a)\mu(b)$ on pairs of distinct indices outside $c$, normalized).
--
--   Differences from the source:
--   - reading: 'classical random variables', 'k < |supp µ|' → finite-valued variables and 0 < k < |supp µ|; reason: as in Lemma 19; k = 0 leaves no k′ < k
--   - encoding: E_{(a,b)∼µ^{∧2}, a,b∉{c}} → the ratio Σ µ(a)µ(b) I(…) / Σ µ(a)µ(b) over distinct a, b outside {c}; reason: the conditional law of µ^{∧2} given a, b ∉ {c}; its normalizer is positive since |supp µ ∖ {c}| ≥ 2
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Corollary 20, p. 20

import Mathlib
import Definitions.hex_d6.hex_7a.Def_ProductStateApprox_Classical

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Corollary 20 (Derandomized Self-Decoupling), Eq. (37), p. 20: for finite-valued `X_1, …, X_n`
with joint law `p`, a distribution `µ` on `[n]` and `0 < k < |supp µ|`, there are `k' < k` and
distinct `c_1, …, c_{k'}` with
`E_{(a,b)∼µ^{∧2}, a,b∉{c}} I(X_a : X_b | X_{c_1}, …, X_{c_{k'}}) ≤ (1/k) E_{i∼µ} I(X_i : X_{−i})`,
the left side the law `µ^{∧2}` (weights `µ(a)µ(b)` on distinct pairs) conditioned on `a, b ∉ {c}`. -/
theorem corollary_20 {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : (∀ i, α i) → ℝ) (hp : IsPMF p) (μ : Fin n → ℝ) (hμ : IsPMF μ) (k : ℕ) (hk : 0 < k)
    (hks : k < suppCard μ) :
    ∃ k' : ℕ, k' < k ∧ ∃ c : Fin k' ↪ Fin n,
      (∑ a, ∑ b, if a ≠ b ∧ a ∉ Finset.univ.map c ∧ b ∉ Finset.univ.map c then
          μ a * μ b * cCMI p {a} {b} (Finset.univ.map c) else 0) /
        (∑ a, ∑ b, if a ≠ b ∧ a ∉ Finset.univ.map c ∧ b ∉ Finset.univ.map c then μ a * μ b else 0)
        ≤ (1 / (k : ℝ)) * ∑ i, μ i * cMI p {i} (Finset.univ.erase i) := by sorry

end ProductStateApprox
