-- Prove2me | Theorems.hex_5b.hex_c2.Thm_APSCounting893_Main_implicit_root_numerator_coefficient_access_with_retained_oracle
-- name    : APSCounting893.Main.implicit_root_numerator_coefficient_access_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:28:50.545137+00:00
-- url     : https://prove2.me/theorems/5bc22757-9f84-53e5-bd92-136c987109b9
-- title:
--   Actual implicit-root numerator coefficients by uniform interpolation
-- statement:
--   Let a positive rational-node oracle $F$ have bit language at level $j$ and uniform exponential representation heights. Native polynomial-time functions give $n,d,N$, a selected affine index, a bounded multi-index $b$, coefficient addresses and a requested packed exponent.
--
--   There is one positive rational-node oracle $G$, with uniform exponential representation heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+89899}P,\qquad G(1^{47}x)=F(x).$$
--   Fix actual rational polynomials $P_0,\ldots,P_{n-1}$ in coordinates $Z_0,\ldots,Z_n$, with degrees at most $d+1$. Suppose $\sum_kb_k\le2N$, $n+1\le|x|$, and the original packets give every actual coefficient of the $P_k$ on the coordinate box below $d+2$. Define
--   $$\Delta=\det\left(\frac{\partial P_k}{\partial Z_{l+1}}\right)_{k,l<n},\qquad
--   R=Z_{i+1}\prod_k(P_k-Z_{k+1})^{b_k}\Delta.$$
--   Put
--   $$W=2+2N(d+1)+nd.$$
--   For a joint exponent $e$ with all coordinates below $W$, whose native packed query is $\sum_le_lW^l$, the output is exactly
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))=[Z^e]R.$$
--
--   The original coefficient box remains $d+2$; the larger radix $W$ is used only for interpolation of the actual numerator. Polynomial values, derivatives, the determinant and interpolation are all computed from the original coefficient data.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.9, printed p. 36 (PDF p. 38), and Lemma 5.11 proof, printed pp. 38–39 (PDF pp. 40–41), computing actual coefficients of the implicit-root numerator by interpolation; Kronecker interpolation is Lemma 3.3, printed p. 20 (PDF p. 22). The explicit radix follows by bounding the degree of the displayed numerator. https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.implicit_root_numerator_coefficient_access_with_retained_oracle
    (F n d N I E : Word → ℕ) (b : Word × ℕ → ℕ)
    (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hb : ComputableTidilyInPolyTime b (encPair encBits encNat) encNat)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+89899) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 47 true++x)=F x) ∧
      ∀ (x : Word) (P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ)
        (i : Fin (n x)) (e : Fin (n x+1) →₀ ℕ),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(P k).totalDegree ≤ d x+1) →
        (∑ k : Fin (n x),b (x,k.val)) ≤ 2*N x →
        (∀ k,e k < (2+2*N x*(d x+1)+n x*d x)) →
        E x=(∑ k : Fin (n x+1),e k*((2+2*N x*(d x+1)+n x*d x))^k.val) →
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let Delta:=(Matrix.of (fun k l : Fin (n x)=>MvPolynomial.pderiv l.succ (P k))).det
        let R:=MvPolynomial.X i.succ*
          (∏ k : Fin (n x),(P k-MvPolynomial.X k.succ)^(b (x,k.val)))*Delta
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=R.coeff e := by sorry
