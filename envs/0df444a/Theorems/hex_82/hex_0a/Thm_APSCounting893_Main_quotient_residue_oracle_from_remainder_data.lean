-- Prove2me | Theorems.hex_82.hex_0a.Thm_APSCounting893_Main_quotient_residue_oracle_from_remainder_data
-- name    : APSCounting893.Main.quotient_residue_oracle_from_remainder_data
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:05:27.245132+00:00
-- url     : https://prove2.me/theorems/820a885d-9b9e-52b4-8e4d-72145e51f41f
-- title:
--   Uniform quotient residues from dividend, divisor and remainder data
-- statement:
--   Let one short graph $H\in C_jP$ provide prime indicators and native query access to the residues of $X$, $D$, and the actual remainder $X\bmod D$. On good headers with prime modulus $p$, suppose these queries are correct and $D$ is relatively prime to $p$.
--
--   One short graph $Q\in C_{j+42}P$ retains the original graph and satisfies
--   $$
--   Q(0z)=\left\lfloor\frac{X(z)}{D(z)}\right\rfloor\bmod p
--   $$
--   on every good prime header. It returns zero on its computational branch for nonprime moduli. Its polynomial output bound and counting level are fixed before the input.
--
--   The construction implements the componentwise quotient step in CRT division. The actual dividend and divisor may be long; only their short residues and the remainder residues are queried. No quotient query is assumed, and the good-header promise is never tested.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, proof of Lemma 4.5, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform implicit componentwise implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.quotient_residue_oracle_from_remainder_data (H X D : Word → ℕ) (Good : Word → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (deltaX deltaRem deltaD : Word → Word)
    (hdX : ComputableTidilyInPolyTime deltaX encBits encBits)
    (hdRem : ComputableTidilyInPolyTime deltaRem encBits encBits)
    (hdD : ComputableTidilyInPolyTime deltaD encBits encBits)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (hX : ∀ z,Good z → (extendedQueryModulus z).Prime → H (deltaX z)=X z%extendedQueryModulus z)
    (hRem : ∀ z,Good z → (extendedQueryModulus z).Prime → H (deltaRem z)=(X z%D z)%extendedQueryModulus z)
    (hD : ∀ z,Good z → (extendedQueryModulus z).Prime → H (deltaD z)=D z%extendedQueryModulus z)
    (hcoprime : ∀ z,Good z → (extendedQueryModulus z).Prime → Nat.Coprime (D z) (extendedQueryModulus z)) :
    ∃ (Q : Word → ℕ) (a b : ℕ),AtCHLevel (j+42) (NaturalGraphLanguage Q) ∧
      (∀ x,(Q x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,Q (true::true::true::x)=H x) ∧
      (∀ z,¬(extendedQueryModulus z).Prime → Q (false::z)=0) ∧
      (∀ z,Good z → (extendedQueryModulus z).Prime → Q (false::z)=(X z/D z)%extendedQueryModulus z) := by sorry
