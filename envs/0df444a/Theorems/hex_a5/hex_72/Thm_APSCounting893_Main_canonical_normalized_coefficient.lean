-- Prove2me | Theorems.hex_a5.hex_72.Thm_APSCounting893_Main_canonical_normalized_coefficient
-- name    : APSCounting893.Main.canonical_normalized_coefficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:37:05.488307+00:00
-- url     : https://prove2.me/theorems/a572a83c-acf8-569b-965d-51be7cbd7112
-- title:
--   Actual canonical normalized coefficients from original target coefficients
-- statement:
--   Let $F$ have bit language at counting level $j$ and uniform exponential representation heights. Assume ordinary polynomial-time machines supply the dimension $n=m+1$, positive initial degrees $d_i\le d$, selected mixed-radix tuple, requested equation and packed exponent, and addresses of the actual boxed coefficients of target polynomials $V_k$ of degree at most $d$. Queried coefficient denominators are positive.
--
--   There is one total oracle $G$, with positive rational-node denominators and uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+180668}P,\qquad G(1^{85}x)=F(x).$$
--   On valid inputs with $n+1\le|x|$, form the canonical initial sets $A_k$, actual initial root $r$, actual initial Jacobian $J$, and actual homotopy
--   $$H_k(t,X)=(1-t)g_k(X)+tV_k(X),\qquad Q(t,X)=J^{-1}H(t,X+r).$$
--   For every joint exponent $e$ with coordinates below $d+2$ and correctly packed code, the designated node gives
--   $$G_{\mathrm{value}}(x)=[t^{e_0}X_0^{e_1}\cdots X_{n-1}^{e_n}]Q_i.$$
--
--   All initial roots, inverse entries and interpolation values are computed from native degree and tuple data and the original target coefficient oracle. No normalized-system coefficient oracle or intermediate algebraic-value oracle is assumed.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.8, printed p. 36 (PDF p. 38), and Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), constructing and interpolating the actual shifted and scaled homotopy. Lemmas 3.3–3.4 provide the Kronecker coefficient recovery. https://arxiv.org/pdf/2602.17904. Implements the normalized-system coefficient step needed in STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.canonical_normalized_coefficient
    (F m T I d E : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+180668) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 85 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+2 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hDegrees : ∀ k : Fin (m x+1),degree (x,k.val) ≤ d x)
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (i : Fin (m x+1)) (e : Fin (m x+2) →₀ ℕ),
        I x=i.val →
        (∀ k,(V k).totalDegree ≤ d x) →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        (∀ k,e k < d x+2) →
        E x=∑ k : Fin (m x+2),e k*(d x+2)^k.val →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun k l=>
          MvPolynomial.eval r (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))
        let H : Fin (m x+1) → MvPolynomial (Fin (m x+1)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (J⁻¹ a b)))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun k : Fin (m x+1)=>MvPolynomial.X k.succ) (Q i)).coeff e := by sorry
