-- Prove2me | Theorems.hex_bb.hex_98.Thm_APSCounting893_Main_ranked_auxiliary_block_is_interval
-- name    : APSCounting893.Main.ranked_auxiliary_block_is_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:52.002021+00:00
-- url     : https://prove2.me/theorems/bb988809-ad52-5f45-b711-fef37e99b2e4
-- title:
--   A consecutive rank-prime product is the actual prime-interval product
-- statement:
--   Let $P(0)=0$ and suppose that for every positive rank $k$, $P(k)$ is an odd prime with exactly $k$ odd primes at most $P(k)$. For any natural offset $r$, width $t$, and block index $i$, the auxiliary product is exactly the corresponding actual prime-block product:
--   $$
--   \prod_{0\le j<t}P(r+it+j+1)
--   =\prod_{P(r+it)<p\le P(r+(i+1)t),\ p\text{ odd prime}}p.
--   $$
--   The statement includes zero width and the zero lower-endpoint tag. These conventions identify an initial odd-prime prefix when the first rank is zero.
--
--   This identifies the ranked auxiliary moduli used in binary reconstruction with the actual interval products used by CRT cofactor computation and division.
-- source:
--   Consecutive-prime auxiliary products in Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, proof of Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; uniform rank interface for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_e3.hex_5f.Def_APSCounting893_Main_AuxiliaryPrimeBlocks
import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
import Mathlib.Data.Nat.Prime.Basic
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.ranked_auxiliary_block_is_interval (P : ℕ → ℕ) (hzero : P 0=0)
    (hPrime : ∀ k,0<k → (P k).Prime) (hOdd : ∀ k,0<k → P k≠2)
    (hRank : ∀ k,0<k → oddPrimeCount (P k)=k) (offset width i : ℕ) :
    auxiliaryPrimeBlock P offset width i=
      crtPrimeBlockProduct (P (offset+i*width)) (P (offset+(i+1)*width)) := by sorry
