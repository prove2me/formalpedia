-- Prove2me | Theorems.hex_73.hex_0f.Thm_APSCounting893_Main_polynomial_odd_prime_supply
-- name    : APSCounting893.Main.polynomial_odd_prime_supply
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:02:58.79706+00:00
-- url     : https://prove2.me/theorems/730f473c-6cd2-4142-9965-10307c4ae748
-- title:
--   A polynomial bound supplying any prescribed number of odd primes
-- statement:
--   For every natural number $k$, there are at least $k$ odd primes no larger than
--   $$
--   Q(k)=4\bigl(8((k+10)^4+1)((k+10)^4+2)+1\bigr).
--   $$
--   Equivalently,
--   $$
--   k\le\pi_{\mathrm{odd}}(Q(k)).
--   $$
--   This explicit polynomial bound supplies a sufficiently long list of short odd primes for the auxiliary CRT moduli in the conversion from Chinese remainder representation to binary. It includes $k=0$.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, proof of Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf: the proof requires sufficiently many distinct short odd primes. The explicit polynomial bound here is an auxiliary elementary sufficient bound for that step, used for Agarwal–Hari–Pandey–Shukla submission #893 Theorem 6.4, pp. 25–26.

import Definitions.hex_36.hex_7c.Def_APSCounting893_Main_OddPrimeCount
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.polynomial_odd_prime_supply (k : ℕ) :
    k ≤ oddPrimeCount (4*(((k+10)^4+1)*(8*((k+10)^4+2))+1)) := by sorry
