-- Prove2me | Theorems.hex_87.hex_34.Thm_APSCounting893_Main_auxiliary_numerator_interval_bound
-- name    : APSCounting893.Main.auxiliary_numerator_interval_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:59:35.52564+00:00
-- url     : https://prove2.me/theorems/87347bde-8232-54d0-a79d-262c72d960b9
-- title:
--   Auxiliary numerator is bounded by the actual extended prime-prefix modulus
-- statement:
--   Let $P(0)=0$, and let $P(k)$ be the odd prime of exact odd-prime rank $k$ for every positive $k$. For an offset $r$, width $t$, and number of blocks $n$, define
--   $$
--   A_i=\prod_{0\le j<t}P(r+it+j+1).
--   $$
--   The product of the first $n$ blocks is the actual prime-interval product
--   $$
--   \prod_{i<n}A_i=\prod_{\substack{P(r)<p\le P(r+nt)\\p\text{ odd prime}}}p.
--   $$
--   If $0\le X<M_r$, where $M_r$ is the product of all odd primes at most $P(r)$, then the auxiliary numerator satisfies
--   $$
--   X\prod_{i<n}\frac{A_i+1}{2}
--   <
--   \prod_{\substack{p\le P(r+nt)\\p\text{ odd prime}}}p.
--   $$
--   The half-factors in this display use natural-number division. This bound places the actual numerator within the canonical representative interval required by CRT block division. Zero width and zero blocks are included.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, proof of Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; canonical prime-prefix formulation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_e3.hex_5f.Def_APSCounting893_Main_AuxiliaryPrimeBlocks
import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.auxiliary_numerator_interval_bound (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime) (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k) (offset width n X : ℕ)
    (hX : X<crtOddPrimeProduct (P offset)) :
    (∏ i : Fin n,auxiliaryPrimeBlock P offset width i.val)=
      crtPrimeBlockProduct (P offset) (P (offset+n*width)) ∧
    X*(∏ i : Fin n,(auxiliaryPrimeBlock P offset width i.val+1)/2)<
      crtOddPrimeProduct (P (offset+n*width)) := by sorry
