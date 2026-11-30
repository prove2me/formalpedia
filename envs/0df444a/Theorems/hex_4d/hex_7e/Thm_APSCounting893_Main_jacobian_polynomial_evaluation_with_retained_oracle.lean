-- Prove2me | Theorems.hex_4d.hex_7e.Thm_APSCounting893_Main_jacobian_polynomial_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.jacobian_polynomial_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:11:10.820662+00:00
-- url     : https://prove2.me/theorems/4d7efb4c-493a-5e96-b3bf-0746eed293f8
-- title:
--   Uniform evaluation of the actual Jacobian determinant at Kronecker points
-- statement:
--   Let $F$ be a natural-number oracle with bit language at counting level $j$, a uniform exponential representation-height bound, and positive rational-node denominators. Suppose the dimension $n(x)\le|x|$, radix $B(x)$, integer base $a(x)$, and row-coefficient addresses are computed uniformly in polynomial time on binary inputs.
--
--   There is one oracle $G$, with positive denominators and a uniform exponential height bound, such that
--   $$\operatorname{Bits}(G)\in C_{j+31093}P,\qquad G(1^{17}x)=F(x).$$
--   For any actual polynomial system $H:\mathbb Q^{n(x)}\to\mathbb Q^{n(x)}$ whose support exponents are below $B(x)>0$, suppose the original coefficient nodes supply every row coefficient in radix-digit order. Then the designated output node represents exactly
--   $$\det DH\left(a(x)^{B(x)^0},\ldots,a(x)^{B(x)^{n(x)-1}}\right).$$
--
--   The determinant is the actual polynomial Jacobian determinant evaluated at the actual Kronecker point. Its entries are constructed from the original coefficient table by explicit binary derivative queries; neither the derivative values nor a Jacobian-determinant oracle is assumed.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), including the actual partial derivatives and determinant of the Jacobian, with Lemma 6.1, printed pp. 42–43 (PDF pp. 44–45), https://arxiv.org/pdf/2602.17904. The explicit hierarchy increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.jacobian_polynomial_evaluation_with_retained_oracle
    (F : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (n B a : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hDim : ∀ x,n x ≤ x.length) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+31093) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 17 true++x)=F x) ∧
      ∀ (x : Word) (H : Fin (n x) → MvPolynomial (Fin (n x)) ℚ),
        0 < B x →
        (∀ i,∀ e∈(H i).support,∀ k,e k < B x) →
        (∀ (i : Fin (n x)) (t : Fin ((B x)^(n x))),
          rationalNodeValue F (coeff (x,(i.val,t.val)))=
            (H i).coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B x)^k.val%B x))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun k : Fin (n x)=>(a x : ℚ)^((B x)^k.val))
            (Matrix.of (fun i k : Fin (n x)=>MvPolynomial.pderiv k (H i))).det := by sorry
