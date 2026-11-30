-- Prove2me | Theorems.hex_cc.hex_3e.Thm_APSCounting893_Main_interval_crt_inverse_criterion
-- name    : APSCounting893.Main.interval_crt_inverse_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:17:01.216138+00:00
-- url     : https://prove2.me/theorems/cc3e664b-fe0b-5969-b0c6-9f71f0925ab3
-- title:
--   CRT cofactor inverse test from two prime prefixes
-- statement:
--   For $A\le B$, let $S_A,S_B$ be the odd primes at most the respective bounds. Write $C_{A,p}$ and $C_{B,p}$ for their prime products with $p$ omitted, and let
--   $$
--   C_{(A,B],p}=\prod_{r\in(S_B\setminus S_A)\setminus\{p\}}r.
--   $$
--   For every prime $p$ and natural numbers $t,h$, the following tests are equivalent:
--   $$
--   C_{(A,B],p}\,t\,h\equiv1\pmod p
--   \quad\Longleftrightarrow\quad
--   C_{B,p}\,t\,h\equiv C_{A,p}\pmod p.
--   $$
--   Both prefix cofactors omit $p$, including when $p$ lies below the interval. The identity permits an inverse test for a block of consecutive prime factors using two prefix cofactor residues, without division by a zero residue.
-- source:
--   Implementation identity for the prime-block basis changes and inverse components in Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemma 4.5 and Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; used for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Mathlib.Data.Nat.Prime.Basic
set_option autoImplicit false
open APSCounting893.Main
open scoped BigOperators

theorem APSCounting893.Main.interval_crt_inverse_criterion (A B p t h : ℕ) (hAB : A≤B) (hp : p.Prime) :
    (((∏ r ∈ (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p,r)%p*t)*h)%p=1 ↔
      ((crtOddPrimeCofactor B p%p*t)*h)%p=crtOddPrimeCofactor A p%p := by sorry
