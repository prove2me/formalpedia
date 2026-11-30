-- Prove2me | Theorems.hex_64.hex_81.Thm_APSCounting893_Main_uniform_auxiliary_quotient_residues
-- name    : APSCounting893.Main.uniform_auxiliary_quotient_residues
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:19.478027+00:00
-- url     : https://prove2.me/theorems/648195a2-5679-554d-aa95-18d6c60b2b31
-- title:
--   The auxiliary quotient has uniform CRT residues from factor residues
-- statement:
--   Suppose a short graph oracle at level $j$ supplies the residues of $X(w)$ and of an odd family $A(w,i)$ at all odd primes, on a semantic promise $G(w)$. The number $N(w)$ of factors and the source queries are ordinary polynomial-time computations. Suppose the same oracle also supplies the stated odd-prime membership flags.
--
--   Let $a,b$ be the first two natural-number fields in $w$, let $D_{a,b}$ be the product of the odd primes in $(a,b]$, and put
--   $$
--   Z(w)=X(w)\prod_{i<N(w)}\frac{A(w,i)+1}{2}.
--   $$
--   There is one short oracle at level $j+580$ supplying
--   $$
--   \left\lfloor\frac{Z(w)}{D_{a,b}}\right\rfloor\bmod p
--   $$
--   at every prime $p$, whenever $G(w)$, $a\le b$, and $Z(w)$ is smaller than the product of all odd primes at most $b$. The oracle retains every value of the original graph on the indicated carry branch. Its graph and output-length bound are total, including off-promise encodings.
--
--   This constructs the actual auxiliary quotient used in CRT-to-binary conversion from modular factor data, including its residue at two. The separate ranked-block identity and numerator bound justify the divisor and representative hypotheses for the consecutive-prime construction.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemma 4.5 and proof of Theorem 4.1, pp. 10–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; uniform oracle implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_auxiliary_quotient_residues (H N X : Word → ℕ) (A : Word → ℕ → ℕ)
    (Good : Word → Prop) (deltaA : Word × (ℕ × ℕ) → Word) (deltaX : Word × ℕ → Word)
    (deltaP : ℕ × ℕ → Word) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hdA : ComputableTidilyInPolyTime deltaA (encPair encBits (encPair encNat encNat)) encBits)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (hresA : ∀ x p,Good x → p.Prime → p≠2 → ∀ i<N x,H (deltaA (x,(p,i)))=A x i%p)
    (hresX : ∀ x p,Good x → p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hodd : ∀ x,Good x → ∀ i<N x,A x i%2=1) :
    ∃ (R : Word → ℕ) (a b : ℕ),AtCHLevel (j+580) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length≤polyBound a b x.length) ∧
      (∀ x,R (true::false::true::false::true::x)=H x) ∧
      (∀ w,Good w → ofBits (unframe w)≤ofBits (unframe (dropFrame w)) →
        X w*(∏ i : Fin (N w),(A w i.val+1)/2)<crtOddPrimeProduct (ofBits (unframe (dropFrame w))) →
        ∀ p,p.Prime → R (false::pairWord w p.bits)=
          ((X w*(∏ i : Fin (N w),(A w i.val+1)/2))/
            crtPrimeBlockProduct (ofBits (unframe w)) (ofBits (unframe (dropFrame w))))%p) := by sorry
