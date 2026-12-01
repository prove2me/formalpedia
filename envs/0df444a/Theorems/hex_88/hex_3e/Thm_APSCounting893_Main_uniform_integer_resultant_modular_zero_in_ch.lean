-- Prove2me | Theorems.hex_88.hex_3e.Thm_APSCounting893_Main_uniform_integer_resultant_modular_zero_in_ch
-- name    : APSCounting893.Main.uniform_integer_resultant_modular_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:01:29.637648+00:00
-- url     : https://prove2.me/theorems/883e0c30-0c8c-5e8c-9222-ef0fe4300f9c
-- title:
--   Uniform modular zero testing for succinct homogeneous integer resultants
-- statement:
--   Let U_0,...,U_n be homogeneous integer polynomials in n+1 variables with positive declared degrees bounded by a binary integer D. Their coefficients are addressed by mixed-radix exponent vectors and supplied by one fixed Counting Hierarchy bit oracle for signed rational nodes with positive denominators and uniform singly exponential representation lengths. The number n, degree metadata, and coefficient addresses are computable uniformly in polynomial time, and n+1 is at most the input-word length.
--
--   There is one total language L in the Counting Hierarchy such that for every valid input word x and every binary modulus $p\ge2$,
--   $$
--   L(\operatorname{pair}(x,\operatorname{bits}(p)))
--   \quad\Longleftrightarrow\quad
--   \operatorname{Res}(\overline U_0,\ldots,\overline U_n)=0
--   \quad\text{in }\mathbb Z/p\mathbb Z.
--   $$
--   Here the bar is coefficientwise reduction modulo p and the resultant is the actual normalized universal integer resultant. No characteristic bound is required; p need not even be prime. The coefficient oracle may use unreduced rational pairs, including denominators divisible by p.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, integer and prime-field cases, printed pp. 48–49 (PDF pp. 50–51), https://arxiv.org/pdf/2602.17904. Applied in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 6.4 and Remark 6.7, printed pp. 25–27.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_integer_resultant_modular_zero_in_ch
    (F N D : Word → ℕ) (degree : Word × ℕ → ℕ)
    (source : Word × (ℕ × ℕ) → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length≤2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits)
    (hPositive : ∀ x i t,0<F (rationalNodeDenominator (source (x,(i,t))))) :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (x : Word) (p : ℕ),2≤p →
      ∀ U : Fin (N x+1) → MvPolynomial (Fin (N x+1)) ℤ,
        N x+1≤x.length →
        (∀ i,i≤N x → 0<degree (x,i)) →
        (∀ i,i≤N x → degree (x,i)≤D x) →
        (∀ i,(U i).IsHomogeneous (degree (x,i.val))) →
        (∀ (i : Fin (N x+1)) (t : Fin ((D x+2)^(N x+1))),
          rationalNodeValue F (source (x,(i.val,t.val)))=
            (((U i).coeff (Finsupp.equivFunOnFinite.symm
              (fun k : Fin (N x+1)=>t.val/(D x+2)^k.val%(D x+2))) : ℤ) : ℚ)) →
        (L (pairWord x p.bits) ↔
          homogeneousResultant (fun i : Fin (N x+1)=>degree (x,i.val))
            (fun i=>MvPolynomial.map (Int.castRingHom (ZMod p)) (U i))=0) := by sorry
