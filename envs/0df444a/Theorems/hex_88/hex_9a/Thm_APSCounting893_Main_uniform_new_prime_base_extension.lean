-- Prove2me | Theorems.hex_88.hex_9a.Thm_APSCounting893_Main_uniform_new_prime_base_extension
-- name    : APSCounting893.Main.uniform_new_prime_base_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:13.60785+00:00
-- url     : https://prove2.me/theorems/889a9d3f-d6be-42d4-8bb8-be1e0f3cc6e5
-- title:
--   Uniform CRT base extension to a fresh prime
-- statement:
--   Let one short integer graph $H\in C_jP$ provide prime indicators and prefix-prime cofactor residues. A native query map supplies $F(w)\bmod p$ only at odd primes in an old basis $S_B$, on input pairs $(w,B)$ satisfying a specified semantic promise. No residue at the fresh prime is supplied.
--
--   There is one short integer graph $R\in C_{j+105}P$ which retains $H$ on its carry branch and, on every promised input with a fresh prime $q\notin S_B$ and $F(w)<M_B=\prod_{p\in S_B}p$, returns
--   $$
--   R(0\langle w,B,q,i\rangle)=F(w)\bmod q.
--   $$
--   The last header field is ignored when computing the new residue. The output length bound and counting level precede all inputs; the prime two and an empty old basis are included.
--
--   This is the fresh-prime branch of CRT base extension. The semantic promise restricts which old-basis residue queries are correct and is never tested by the construction.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemma 4.4, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform implicit implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_new_prime_base_extension (H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtOddPrimeModuli B → H (deltaR (pairWord w B.bits,p))=F w%p) :
    ∃ (R : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+105) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,R (true::x)=H x) ∧
      (∀ x,((extendedQueryExtra x).Prime ∧ extendedQueryExtra x ∉ crtOddPrimeModuli (extendedQueryBound x) ∧
        F (extendedQueryWord x)<crtOddPrimeProduct (extendedQueryBound x) ∧ Good (extendedQueryWord x) (extendedQueryBound x)) → R (false::x)=F (extendedQueryWord x)%extendedQueryExtra x) := by sorry
