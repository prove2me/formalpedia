-- Prove2me | Theorems.hex_4a.hex_1e.Thm_ProductStateApprox_eq_17
-- name    : ProductStateApprox.eq_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:30.271477+00:00
-- url     : https://prove2.me/theorems/4a1e6a31-c556-5297-8321-6bd42fb08c23
-- title:
--   Eq. (17) — a permutation-symmetric $p$ has $\|p^{X_1\dots X_k}-\int\mu(dq)q^{\otimes k}\|_1\le\sqrt{2k^2\ln|\Sigma|/(n-k)}$
-- statement:
--   Let $p$ be a permutation-symmetric probability distribution on $\Sigma^n$, $\Sigma$ finite and nonempty, and $0<k<n$. Then there is a finitely supported measure $\mu$ on distributions $q$ over $\Sigma$ (weights $w_s$ on distributions $q_s$) with
--   $$\Big\|p^{X_1,\dots,X_k}-\int\mu(dq)\,q^{\otimes k}\Big\|_1\le\sqrt{\frac{2k^2\ln|\Sigma|}{n-k}},$$
--   $\|\cdot\|_1$ the $\ell_1$ distance on $\Sigma^k$.
--
--   Differences from the source:
--   - generalization: 'there is a measure µ on distributions over Σ' → a finitely supported mixture Σ_s w_s q_s^{⊗k} (r distributions q_s, weights w_s); reason: a finitely supported measure is a measure, so this existence claim implies the printed one (the derivation from Theorem 15 produces a finite mixture of conditional laws)
--   - reading: k, n with t = n − k → 0 < k < n and Σ nonempty; reason: the bound divides by n − k; k = 0 is the trivial 0-marginal
--   - encoding: 'p permutation symmetric' → p (x ∘ π) = p x for every permutation π of Fin n and every x; reason: invariance under permuting the n coordinates
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Eq. (17), de Finetti bound for permutation-symmetric distributions, p. 16

import Mathlib
import Definitions.hex_a3.hex_18.Def_ProductStateApprox_DeFinetti

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Eq. (17), p. 16 (de Finetti bound for permutation-symmetric distributions, from Theorem 15
with `t = n − k`): for a permutation-symmetric distribution `p` on `Σ^n` and `0 < k < n` there is
a (finitely supported) mixture `µ` of distributions `q` on `Σ` with
`‖p^{X_1…X_k} − ∫ µ(dq) q^{⊗k}‖₁ ≤ √(2k² ln|Σ| / (n − k))`. -/
theorem eq_17 {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (p : (Fin n → α) → ℝ) (hp : IsPMF p) (hsymm : ∀ (π : Equiv.Perm (Fin n)) x, p (x ∘ π) = p x)
    (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → α → ℝ), IsPMF w ∧ (∀ s, IsPMF (q s)) ∧
      ∑ y : Fin k → α, |lawOn p (Fin.castLEEmb hkn.le) y - ∑ s, w s * ∏ l, q s (y l)| ≤
        Real.sqrt (2 * (k : ℝ) ^ 2 * Real.log (Fintype.card α) / ((n : ℝ) - k)) := by sorry

end ProductStateApprox
