-- Prove2me | Theorems.hex_d6.hex_41.Thm_APSCounting893_Main_multivariate_coefficient_access_with_retained_oracle
-- name    : APSCounting893.Main.multivariate_coefficient_access_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:54:33.107201+00:00
-- url     : https://prove2.me/theorems/d641fc83-b00e-575d-b388-130e1564c1b9
-- title:
--   Uniform multivariate coefficient recovery retaining the existing oracle
-- statement:
--   Let $F$ be a natural-number oracle with bit language in counting level $j$, a uniform exponential representation-height bound, and positive rational-node denominators. Suppose the dimension $n(x)$, radix $B(x)$, requested packed exponent $E(x)$, and value addresses $V(x,a)$ are uniformly polynomial-time computable on their binary inputs.
--
--   There is one oracle $G$, with positive denominators and a uniform exponential height bound, such that
--   $$\operatorname{Bits}(G)\in C_{j+9951}P,\qquad G(1^6x)=F(x).$$
--   For every actual polynomial $p\in\mathbb Q[X_0,\ldots,X_{n(x)-1}]$ and exponent vector $e$, assume $n(x)\le|x|$, $B(x)>0$, all exponents in the support of $p$ and all coordinates of $e$ are strictly below $B(x)$, and
--   $$E(x)=\sum_{i<n(x)}e_iB(x)^i.$$
--   If the original nodes supply the actual Kronecker-grid evaluations
--   $$\operatorname{value}_F(V(x,a))=
--   p\left((a+1)^{B(x)^0},\ldots,(a+1)^{B(x)^{n(x)-1}}\right)
--   \quad(0\le a\le B(x)^{n(x)}),$$
--   then the designated output node represents exactly
--   $$[X^e]p.$$
--
--   The hierarchy increase is independent of the dimension and degrees. The retained oracle permits later stages to use the original values as well as the recovered coefficient.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 3.3 (uniform multivariate coefficient extraction by Kronecker substitution), printed p. 20 (PDF p. 22), with Lemma 3.2 (univariate interpolation), printed pp. 18–19, and Lemma 6.1 (fixed-depth rational simulation in the counting hierarchy), printed pp. 42–43, https://arxiv.org/pdf/2602.17904. The explicit hierarchy increase and retained oracle are formal implementation details. Supports AGS Lemmas 5.11–5.13, invoked by Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.multivariate_coefficient_access_with_retained_oracle
    (F : Word → ℕ) (V : Word × ℕ → Word) (n B E : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+9951) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (e : Fin (n x) →₀ ℕ),
        n x ≤ x.length → 0 < B x →
        (∀ a∈p.support,∀ i,a i < B x) → (∀ i,e i < B x) →
        E x=(∑ i : Fin (n x),e i*(B x)^i.val) →
        (∀ a : Fin ((B x)^(n x)+1),
          rationalNodeValue F (V (x,a.val))=
            MvPolynomial.eval (fun i : Fin (n x)=>((a.val : ℚ)+1)^((B x)^i.val)) p) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=p.coeff e := by sorry
