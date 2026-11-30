-- Prove2me | Theorems.hex_88.hex_b7.Thm_APSCounting893_Main_uniform_prime_block_division
-- name    : APSCounting893.Main.uniform_prime_block_division
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:23:30.333128+00:00
-- url     : https://prove2.me/theorems/88b7ec73-8540-595c-96f1-21f3d3f5ab69
-- title:
--   Uniform division by an actual prime-block product in CRT form
-- statement:
--   Let the first two fields of a word $w$ encode bounds $A\le B$. Put
--   $$
--   M_B=\prod_{p\in S_B}p,
--   \qquad D=\prod_{p\in S_B\setminus S_A}p,
--   $$
--   where $S_T$ is the odd-prime prefix up to $T$. Suppose one short graph $H\in C_jP$ supplies actual prefix cofactor residues, prime indicators, and native queries for the residues of $X(w)$ at every prime in $S_B$ on good words.
--
--   One short graph $C\in C_{j+436}P$ retains $H$ and satisfies
--   $$
--   C(0\langle w,p\rangle)=\left\lfloor\frac{X(w)}D\right\rfloor\bmod p
--   $$
--   for every good word with $X(w)<M_B$ and every prime $p$, including two. Its polynomial output bound and counting level precede all inputs.
--
--   This is the prime-block case of CRT division used by binary reconstruction. It constructs the actual remainder, bounded inverses and quotient residues, and converts the quotient to arbitrary prime moduli. No quotient oracle or expanded integer input is assumed. Empty divisor blocks and empty lower prefixes are included.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemma 4.5 and its proof, p. 11; consecutive odd-prime blocks used in Theorem 4.1, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform implicit implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_prime_block_division (H X : Word → ℕ) (Good : Word → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaX : Word × ℕ → Word) (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hX : ∀ w,Good w → ∀ p ∈ crtOddPrimeModuli ((ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame w)))),H (deltaX (w,p))=X w%p) :
    ∃ (C : Word → ℕ) (a b : ℕ),AtCHLevel (j+436) (NaturalGraphLanguage C) ∧
      (∀ x,(C x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,C (true::x)=H x) ∧
      (∀ w,Good w → (ofBits (Turing.MultiTapeTM.unframe w))≤(ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame w))) → X w<crtOddPrimeProduct ((ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame w)))) →
        ∀ p,p.Prime → C (false::pairWord w p.bits)=(X w/crtPrimeBlockProduct ((ofBits (Turing.MultiTapeTM.unframe w))) ((ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame w)))))%p) := by sorry
