-- Prove2me | Theorems.hex_c1.hex_b3.Thm_MlDsaRing_negMul_bound
-- name    : MlDsaRing.negMul_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T01:49:17.06234+00:00
-- url     : https://prove2.me/theorems/c1b3a730-74e5-535b-b463-0251004ab13d
-- title:
--   Product of a challenge polynomial and a short polynomial has coefficients of size at most tau*eta
-- statement:
--   **The product of a challenge and a small polynomial is small.** Let $n\ge1$, $\tau,\eta\in\mathbb N$. Let $c\in\mathbb Z^n$ have every entry in $\{-1,0,1\}$ and at most $\tau$ nonzero entries, and let $s\in\mathbb Z^n$ have $|s_j|\le\eta$ for all $j$. Then every coefficient of $c\cdot s$ in $\mathbb Z[X]/(X^n+1)$ satisfies $|(c\cdot s)_k|\le\tau\eta$. In ML-DSA, $c$ is the challenge polynomial of $\tau$ coefficients $\pm1$ (FIPS 204 Table 1) and $s$ is a private-key polynomial of norm at most $\eta$, so $\|c\mathbf s_2\|_\infty\le\beta=\tau\eta$; this is the bound that Algorithm 7 (signing, lines 21 to 23) and the correctness argument rely on. The statement allows fewer than $\tau$ nonzero entries (a stronger hypothesis than "exactly $\tau$" is not needed) and the bound is attained for suitable $c,s$. Limits: single ring multiplication only.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Section 2.3 (norm), Section 2.5 (ring R_q), Table 1 (beta = tau * eta), Algorithm 7 lines 21 to 23

import Mathlib
import Definitions.hex_c2.hex_a6.Def_MlDsaRing

namespace MlDsaRing

/-- FIPS 204 Section 6 (`β = τ·η`): if `c` has entries in `{-1, 0, 1}` with at most `τ` nonzero, and every
entry of `s` has absolute value at most `η`, then every coefficient of the product `c·s` in
`Z[X]/(X^n + 1)` has absolute value at most `τ·η`. -/
theorem negMul_bound {n : ℕ} [NeZero n] (τ η : ℕ) (c s : Fin n → ℤ)
    (hc : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) (hw : weight c ≤ τ)
    (hs : ∀ j, |s j| ≤ (η : ℤ)) (k : Fin n) :
    |negMul c s k| ≤ ((τ * η : ℕ) : ℤ) := by sorry

end MlDsaRing
