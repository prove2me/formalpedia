-- Prove2me | Theorems.hex_8e.hex_b8.Thm_APSCounting893_Main_shared_prime_count_oracle
-- name    : APSCounting893.Main.shared_prime_count_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:02:40.547417+00:00
-- url     : https://prove2.me/theorems/8eb8df1a-2e0f-5d85-a4ae-7dfc35ff9876
-- title:
--   Uniform odd-prime counting with a shared preceding oracle
-- statement:
--   Let $F$ have its bit language in $C_jP$ and a fixed singly exponential bound on output bit length. There are total natural-number families $R,C$ and fixed polynomial resource bounds such that
--   $$
--   \operatorname{Graph}(R)\in C_{j+59}P,
--   \qquad
--   \operatorname{Graph}(C)\in C_{j+72}P.
--   $$
--   The values of $R$ have at most $|x|+1$ bits; those of $C$ have polynomial bit length. The same family $C$ both retains every value of $R$ and counts all odd primes up to a binary bound:
--   $$
--   C(1x)=R(x),\qquad C(0B)=\pi_{\mathrm{odd}}(\operatorname{value}(B)).
--   $$
--   Furthermore, $R$ retains every bit query to the tagged factor family associated with $F$ as a zero or one value on its copy input. Thus subsequent CRT stages can access prime counts and previous bit information through one short value graph. The hierarchy levels and resource constants are chosen before any query.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Theorem 4.1 proof, pp. 10–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The proof constructs the list of short primes for CRT conversion; bounded counting and the shared-oracle carry encoding formalized here support Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_36.hex_7c.Def_APSCounting893_Main_OddPrimeCount
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.shared_prime_count_oracle (F : Word → ℕ) (j c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    ∃ (R C : Word → ℕ) (e f : ℕ),
      AtCHLevel (j+59) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length ≤ x.length+1) ∧
      AtCHLevel (j+72) (NaturalGraphLanguage C) ∧
      (∀ x,(C x).bits.length ≤ polyBound e f x.length) ∧
      (∀ x,C (true::x)=R x) ∧
      (∀ B : Word,C (false::B)=oddPrimeCount (ofBits B)) ∧
      (∀ q : Word,
        (NaturalBitLanguage (taggedFactorFamily F) q →
          R (carriedFactorBitDomain q)=1) ∧
        (¬NaturalBitLanguage (taggedFactorFamily F) q →
          R (carriedFactorBitDomain q)=0)) := by sorry
