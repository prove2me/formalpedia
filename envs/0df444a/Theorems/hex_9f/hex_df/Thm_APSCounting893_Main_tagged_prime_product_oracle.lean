-- Prove2me | Theorems.hex_9f.hex_df.Thm_APSCounting893_Main_tagged_prime_product_oracle
-- name    : APSCounting893.Main.tagged_prime_product_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:52:28.418547+00:00
-- url     : https://prove2.me/theorems/9fdf78d5-a7d9-5438-b920-b11a9546a5bb
-- title:
--   One short residue oracle retains input bits and prime products
-- statement:
--   Let $F$ be a total natural-number family whose bit language is in $C_jP$ and whose output bit lengths satisfy a fixed singly exponential bound. For fixed index-width constants $a,b$, there is a total natural-number family $R$ such that
--   $$
--   \operatorname{Graph}(R)\in C_{j+55}P,
--   \qquad
--   \operatorname{bitlength}(R(x))\le |x|+1.
--   $$
--   For every decoded prime modulus, $R$ returns the actual residue of the finite product in the tagged factor family. It also retains every original bit-language query:
--   $$
--   R(\operatorname{Copy}(q))=
--   \begin{cases}
--   1,&q\in\operatorname{Bit}(F),\\
--   0,&q\notin\operatorname{Bit}(F).
--   \end{cases}
--   $$
--   Thus one uniformly bounded value graph supplies both new prime-product information and the previous bit oracle. Values on other malformed or nonprime-modulus inputs remain total and short. This shared interface is useful for continuing the CRT construction through counting, inversion, and coefficient-bit operations without introducing independent arithmetic oracles.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, author manuscript Section 4, Steps 1–3 and Lemma 4.1, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Tagged inputs and the carry interface are auxiliary uniform encodings for this CRT algorithm, used in Agarwal, Hari, Pandey and Shukla, submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_d3.hex_cf.Def_APSCounting893_Main_TaggedPrimeFactors
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.tagged_prime_product_oracle
    (F : Word → ℕ) (j a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    ∃ R : Word → ℕ,
      AtCHLevel (j+55) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length ≤ x.length+1) ∧
      (∀ base : Word,(ofBits (Turing.MultiTapeTM.dropFrame base)).Prime →
        R base=implicitPrimeProductValue (taggedFactorFamily F) a b base) ∧
      (∀ q : Word,
        (NaturalBitLanguage F q → R (carriedFactorBitDomain q)=1) ∧
        (¬NaturalBitLanguage F q → R (carriedFactorBitDomain q)=0)) := by sorry
