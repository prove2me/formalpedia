-- Prove2me | Theorems.hex_d9.hex_c5.Thm_BoundedRandDistortion_claim_B_4_consistent_mixture
-- name    : BoundedRandDistortion.claim_B_4_consistent_mixture
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:08.503343+00:00
-- url     : https://prove2.me/theorems/d9c573d3-ecf3-5bf8-83fb-5097e4088c6c
-- title:
--   Claim B.4 — the consistent-case mixture is below $3$
-- statement:
--   Let $\alpha=\frac1{24}L_k$, $\tilde\beta=\frac19L_k$, $\varepsilon_1=\frac1{150000}L_k^3$, $\varepsilon_2=\frac1k$ and $\mu=1-\frac1{2000}L_k^2$. For every integer $k\ge7$: $\mu(3+28\varepsilon_1)+(1-\mu)(1+2\lambda(\frac12+\tilde\beta,k,\varepsilon_2))(1+4\alpha)<3$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08871v2, Claim B.4, p. 46 (PDF 48)

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Claim B.4 (PDF p. 48). With `α = L_k/24`, `β̃ = L_k/9`, `ε₁ = L_k³/150000`, `ε₂ = 1/k` and
`μ = 1 − L_k²/2000`, for every integer `k ≥ 7`:
`μ (3 + 28ε₁) + (1 − μ)(1 + 2λ(1/2 + β̃, k, ε₂))(1 + 4α) < 3`. -/
theorem claim_B_4_consistent_mixture (k : ℕ) (hk : 7 ≤ k) :
    (1 - 1 / 2000 * Lk k ^ 2) * (3 + 28 * (1 / 150000 * Lk k ^ 3)) +
      (1 - (1 - 1 / 2000 * Lk k ^ 2)) *
        ((1 + 2 * lam (1 / 2 + 1 / 9 * Lk k) k (1 / (k : ℝ))) * (1 + 4 * (1 / 24 * Lk k))) <
      3 := by sorry

end BoundedRandDistortion
