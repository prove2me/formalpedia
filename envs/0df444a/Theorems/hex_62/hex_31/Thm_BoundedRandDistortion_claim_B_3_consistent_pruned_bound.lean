-- Prove2me | Theorems.hex_62.hex_31.Thm_BoundedRandDistortion_claim_B_3_consistent_pruned_bound
-- name    : BoundedRandDistortion.claim_B_3_consistent_pruned_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:57.167483+00:00
-- url     : https://prove2.me/theorems/62310462-9ce6-5204-9e52-6ae7aa5c06d2
-- title:
--   Claim B.3 — the consistent-case pruned bound is at most $3-\frac12L_k+L_k^2$
-- statement:
--   Let $\alpha=\frac1{24}L_k$, $\tilde\beta=\frac19L_k$ and $\varepsilon_2=\frac1k$. For every integer $k\ge7$: $(1+2\lambda(\frac12+\tilde\beta,k,\varepsilon_2))(1+4\alpha)\le3-\frac12L_k+L_k^2$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08871v2, Claim B.3, p. 45 (PDF 47)

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Claim B.3 (PDF p. 47). With `α = L_k/24`, `β̃ = L_k/9` and `ε₂ = 1/k`, for every integer
`k ≥ 7`: `(1 + 2λ(1/2 + β̃, k, ε₂)) (1 + 4α) ≤ 3 − L_k/2 + L_k²`. -/
theorem claim_B_3_consistent_pruned_bound (k : ℕ) (hk : 7 ≤ k) :
    (1 + 2 * lam (1 / 2 + 1 / 9 * Lk k) k (1 / (k : ℝ))) * (1 + 4 * (1 / 24 * Lk k)) ≤
      3 - 1 / 2 * Lk k + Lk k ^ 2 := by sorry

end BoundedRandDistortion
