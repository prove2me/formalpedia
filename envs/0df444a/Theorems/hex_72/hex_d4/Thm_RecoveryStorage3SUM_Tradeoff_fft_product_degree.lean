-- Prove2me | Theorems.hex_72.hex_d4.Thm_RecoveryStorage3SUM_Tradeoff_fft_product_degree
-- name    : RecoveryStorage3SUM.Tradeoff.fft_product_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:44.215295+00:00
-- url     : https://prove2.me/theorems/72d4ed63-fb29-5fb2-9bf6-57ba0eb86301
-- title:
--   Section 5.3: the FFT product $P_SP_T$ has degree $<2p$
-- statement:
--   The FFT product has degree less than $2p$, from Section 5.3 ('Computing the check'), p.15.
--
--   Let $p\ge1$ and let $S,T:\mathbb N\to\mathbb Z$. Form the polynomials with coefficient vectors $S$ and $T$ restricted to $[p]$:
--
--   $$P_S(X)=\sum_{u\in[p]}S_u X^u,\qquad P_T(X)=\sum_{v\in[p]}T_v X^v .$$
--
--   Then for every $k\ge2p-1$ the coefficient of $X^k$ in $P_SP_T$ is zero; that is, the product has degree less than $2p-1$, and in particular less than $2p$.
--
--   The certification step computes the cyclic convolutions $\sum_{u\in[p]}S_i[u]\,T_j[(r-u)\bmod p]$ by multiplying these polynomials with an FFT and adding the coefficient of $X^{r+p}$ to that of $X^r$ for $r\in[p]$. The degree bound shows that the folded positions $r+p$ with $r\in[p]$ cover every coefficient beyond position $p-1$, so no part of the product is lost.
--
--   **Formalization Note** The theorem is stated with Lean's `open Polynomial`, so `C` and `X` are the polynomial constant and the indeterminate.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3 ('The arrays S_i and T_j are the coefficient vectors of two polynomials of degree less than p. The fast Fourier transform multiplies these polynomials in O(p log p) time, and the product has degree less than 2p'), p.15

import Mathlib
open Polynomial

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.3, p.15 ("The arrays `S_i` and `T_j` are the coefficient vectors of two
polynomials of degree less than `p` ... the product has degree less than `2p`"): the product of
two polynomials with coefficient vectors supported on `[p]` has zero coefficient at every
`k ≥ 2p - 1`. -/
theorem fft_product_degree (p : ℕ) (hp : 0 < p) (S T : ℕ → ℤ) (k : ℕ) (hk : 2 * p ≤ k + 1) :
    ((∑ u ∈ Finset.range p, C (S u) * X ^ u) * (∑ v ∈ Finset.range p, C (T v) * X ^ v)).coeff k
      = 0 := by sorry

end RecoveryStorage3SUM.Tradeoff
