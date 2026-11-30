-- Prove2me | Theorems.hex_a1.hex_83.Thm_APSCounting893_Main_shifted_kronecker_polynomial_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.shifted_kronecker_polynomial_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:19:11.393309+00:00
-- url     : https://prove2.me/theorems/a1839b39-9ae5-5dad-98c4-e86fa01a2b28
-- title:
--   Uniform actual polynomial evaluation at shifted Kronecker points
-- statement:
--   Let $F$ be a natural-number oracle with bit language at counting level $j$ and a uniform exponential representation-height bound. Suppose $n(x),B(x),a(x)$ and the magnitude, sign and denominator addresses for polynomial coefficients and shift coordinates are uniformly polynomial-time computable on binary inputs. All queried denominators are positive.
--
--   There is one oracle $G$, with positive rational-node denominators and a uniform exponential height bound, such that
--   $$\operatorname{Bits}(G)\in C_{j+22209}P,\qquad G(1^{12}x)=F(x).$$
--   For every actual polynomial $p$ in $n(x)\le|x|$ variables with support exponents below $B(x)$, if the coefficient queries give the actual boxed coefficients of $p$, then the designated output node represents
--   $$p\left(a(x)^{B(x)^0}+r_0(x),\ldots,
--   a(x)^{B(x)^{n(x)-1}}+r_{n(x)-1}(x)\right),$$
--   where each $r_i(x)$ is the actual rational represented by the selected shift fields.
--
--   The coefficient and shift fields may lie in different retained components of $F$. This computes the actual shift substitution used in the normalized homotopy, with no explicit small-input assumption on the shift coordinates or evaluation points.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.8 and Lemma 5.10, printed pp. 36–38 (PDF pp. 38–40), specifically evaluation of h(t,x+r), with uniform multivariate evaluation in Lemma 3.3 and rational simulation in Lemma 6.1, https://arxiv.org/pdf/2602.17904. The explicit hierarchy increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.shifted_kronecker_polynomial_evaluation_with_retained_oracle
    (F : Word → ℕ) (n B a : Word → ℕ)
    (coeffMag coeffSign coeffDen rootMag rootSign rootDen : Word × ℕ → Word)
    (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits encNat) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits encNat) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits encNat) encBits)
    (hRootMag : ComputableTidilyInPolyTime rootMag (encPair encBits encNat) encBits)
    (hRootSign : ComputableTidilyInPolyTime rootSign (encPair encBits encNat) encBits)
    (hRootDen : ComputableTidilyInPolyTime rootDen (encPair encBits encNat) encBits)
    (hCoeffPositive : ∀ x i,0 < F (coeffDen (x,i)))
    (hRootPositive : ∀ x i,0 < F (rootDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22209) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ),
        n x ≤ x.length →
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(n x)),
          (if (F (coeffSign (x,t.val))).testBit 0 then -(F (coeffMag (x,t.val)) : ℚ)
            else (F (coeffMag (x,t.val)) : ℚ))/(F (coeffDen (x,t.val)) : ℚ)=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (n x)=>
            (a x : ℚ)^((B x)^i.val)+
            (if (F (rootSign (x,i.val))).testBit 0 then -(F (rootMag (x,i.val)) : ℚ)
              else (F (rootMag (x,i.val)) : ℚ))/(F (rootDen (x,i.val)) : ℚ)) p := by sorry
