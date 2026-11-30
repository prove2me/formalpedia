-- Prove2me | Theorems.hex_6e.hex_db.Thm_APSCounting893_Main_auxiliary_prime_blocks
-- name    : APSCounting893.Main.auxiliary_prime_blocks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:20:30.067125+00:00
-- url     : https://prove2.me/theorems/6edb047e-3c83-52ab-9dfd-de3838cb3f26
-- title:
--   Large coprime auxiliary CRT moduli from consecutive prime ranks
-- statement:
--   Let $P(r)$ be a prime of odd-prime rank $r$ for every positive $r$, and suppose $P(r)\le Q(r)$, where
--   $$
--   Q(r)=4\bigl(8((r+10)^4+1)((r+10)^4+2)+1\bigr).
--   $$
--   Choose a size parameter $B$, a bound $M_0$ for the earlier moduli, and an offset $o\ge\pi_{\mathrm{odd}}(M_0)$. Define
--   $$
--   A_i=\prod_{j=0}^{B}P(o+i(B+1)+j+1).
--   $$
--   Then $A_i>2^B$ for every $i$, and distinct $A_i,A_{i'}$ are coprime. Every positive integer $m\le M_0$ is coprime to every $A_i$. The products satisfy the explicit upper bound
--   $$
--   A_i\le Q(o+(i+1)(B+1))^{B+1}.
--   $$
--   These are actual finite products. The lower bound makes them exceed an earlier CRT product whose bit length is at most $B$; the upper bound controls their implicit representation sizes.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, proof of Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf: disjoint blocks of consecutive short odd primes form large pairwise coprime auxiliary moduli. The bit-length-based block size and explicit polynomial prime bound here are sufficient variants for the same CRT construction used in Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_e3.hex_5f.Def_APSCounting893_Main_AuxiliaryPrimeBlocks
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.auxiliary_prime_blocks (P : ℕ → ℕ)
    (hPrime : ∀ k : ℕ,0 < k → (P k).Prime)
    (hRank : ∀ k : ℕ,0 < k → oddPrimeCount (P k)=k)
    (hUpper : ∀ k : ℕ,0 < k →
      P k ≤ 4*(((k+10)^4+1)*(8*((k+10)^4+2))+1))
    (offset B maxModulus : ℕ) (hOffset : oddPrimeCount maxModulus ≤ offset) :
    (∀ i : ℕ,2^B < auxiliaryPrimeBlock P offset (B+1) i) ∧
    (∀ i j : ℕ,i≠j →
      (auxiliaryPrimeBlock P offset (B+1) i).Coprime
        (auxiliaryPrimeBlock P offset (B+1) j)) ∧
    (∀ m : ℕ,0 < m → m ≤ maxModulus → ∀ i : ℕ,
      m.Coprime (auxiliaryPrimeBlock P offset (B+1) i)) ∧
    (∀ i : ℕ,auxiliaryPrimeBlock P offset (B+1) i ≤
      (4*(((offset+(i+1)*(B+1)+10)^4+1)*
        (8*((offset+(i+1)*(B+1)+10)^4+2))+1))^(B+1)) := by sorry
