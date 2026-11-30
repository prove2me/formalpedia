-- Prove2me | Theorems.hex_a6.hex_6a.Thm_APSCounting893_Main_uniform_prime_block_base_extension
-- name    : APSCounting893.Main.uniform_prime_block_base_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:52:12.212985+00:00
-- url     : https://prove2.me/theorems/a66a5e5a-902d-4bce-81bc-5f68a03366cf
-- title:
--   Uniform CRT base conversion from an actual prime block
-- statement:
--   Let a short graph $H\in C_jP$ provide prefix-prime cofactor residues and prime indicators. Native queries supply the residues of an integer $F(w)$ at the primes of the block $S_{(A,B]}$, only on the specified promised pairs $(w,B)$. The lower endpoint $A$ is read from the first field of $w$.
--
--   One short graph $K\in C_{j+124}P$ retains all original graph values and returns
--   $$
--   K(0\langle w,B,q,i\rangle)=F(w)\bmod q
--   $$
--   whenever $A\le B$, the pair $(w,B)$ satisfies the promise, $F(w)<M_{(A,B]}$, and $q$ is any prime. The final header field is ignored. For a prime outside the block, no residue at that prime is an input requirement. The output clock and counting level are fixed before all inputs.
--
--   The prime $q$ may lie below the block or equal two. The construction combines direct old-basis lookup with the fresh-prime CRT search required by division and binary reconstruction. The original graph is retained through a fixed one-bit tag.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemma 4.4 and prime blocks in Lemma 4.5 and Theorem 4.1, pp. 10–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform implicit implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
import Definitions.hex_06.hex_ad.Def_APSCounting893_Main_CRTPrimeBlockTrials
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_prime_block_base_extension (H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtPrimeBlockModuli (ofBits (unframe w)) B → H (deltaR (pairWord w B.bits,p))=F w%p) :
    ∃ (C : Word → ℕ) (a b : ℕ),AtCHLevel (j+124) (NaturalGraphLanguage C) ∧
      (∀ x,(C x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,C (true::x)=H x) ∧
      (∀ x,ofBits (unframe (extendedQueryWord x))≤extendedQueryBound x →
        F (extendedQueryWord x)<crtPrimeBlockProduct (ofBits (unframe (extendedQueryWord x))) (extendedQueryBound x) →
        Good (extendedQueryWord x) (extendedQueryBound x) → (extendedQueryExtra x).Prime →
        C (false::x)=F (extendedQueryWord x)%extendedQueryExtra x) := by sorry
