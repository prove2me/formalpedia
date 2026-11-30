-- Prove2me | Theorems.hex_65.hex_fa.Thm_APSCounting893_Main_derivative_polynomial_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.derivative_polynomial_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:05:40.450585+00:00
-- url     : https://prove2.me/theorems/65fa2229-2041-5fa6-8ae0-e995b4df768c
-- title:
--   Uniform actual derivative evaluation at Kronecker points
-- statement:
--   Let $F$ be a natural-number oracle with bit language at counting level $j$, a uniform exponential representation-height bound, and positive rational-node denominators. Let the dimension $n(x)$, radix $B(x)$, selected derivative coordinate $I(x)$, integer base $a(x)$, and coefficient-node addresses be uniformly polynomial-time computable on binary inputs.
--
--   There is one oracle $G$ with positive denominators and a uniform exponential height bound such that
--   $$\operatorname{Bits}(G)\in C_{j+22209}P,\qquad G(1^{12}x)=F(x).$$
--   For every actual polynomial $p\in\mathbb Q[X_0,\ldots,X_{n(x)-1}]$, suppose $n(x)\le|x|$, $B(x)>0$, its support exponents are below $B(x)$, and its coefficient nodes are supplied in radix-digit order. If $I(x)=i$, then the designated output node represents
--   $$\frac{\partial p}{\partial X_i}
--   \left(a(x)^{B(x)^0},\ldots,a(x)^{B(x)^{n(x)-1}}\right).$$
--
--   The coefficient shifts, binary exponent multipliers, and the zero boundary case are computed by explicit finite polynomial-time query machines. Actual derivative values are derived from the original coefficient table; a derivative-value oracle is not an input assumption.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), especially the actual partial-derivative computation used for the Jacobian, with Lemma 3.3 (Kronecker evaluation), printed p. 20, and Lemma 6.1, printed pp. 42–43, https://arxiv.org/pdf/2602.17904. The explicit counting-level increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.derivative_polynomial_evaluation_with_retained_oracle
    (F : Word → ℕ) (coeff : Word × ℕ → Word) (n B I a : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22209) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (i : Fin (n x)),
        n x ≤ x.length → 0 < B x → I x=i.val →
        (∀ e∈p.support,∀ k,e k < B x) →
        (∀ t : Fin ((B x)^(n x)),rationalNodeValue F (coeff (x,t.val))=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B x)^k.val%B x))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun k : Fin (n x)=>(a x : ℚ)^((B x)^k.val))
            (MvPolynomial.pderiv i p) := by sorry
