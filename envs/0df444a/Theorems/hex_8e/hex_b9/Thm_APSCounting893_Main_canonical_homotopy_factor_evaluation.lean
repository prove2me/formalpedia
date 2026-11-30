-- Prove2me | Theorems.hex_8e.hex_b9.Thm_APSCounting893_Main_canonical_homotopy_factor_evaluation
-- name    : APSCounting893.Main.canonical_homotopy_factor_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:02:01.356594+00:00
-- url     : https://prove2.me/theorems/8eb925b0-60de-40bd-82e0-1079fdef5f04
-- title:
--   Actual last homotopy factor evaluated at computed root truncations
-- statement:
--   Let the original coefficient oracle $F$ have bit language at level $j$ and uniform exponential representation heights. Native polynomial-time data supply the dimension $n=m+1$, positive initial degrees, selected mixed-radix tuple, common target degree bound $d$, truncation order $M$, evaluation integer $a$, and actual boxed coefficients of the target equations and last target polynomial $p$. All queried denominators are positive.
--
--   There is a total positive-denominator oracle $G$, with uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+392596}P,\qquad G(1^{182}x)=F(x).$$
--   For a valid tuple with $n+1\le|x|$, let $\rho$ be its actual formal homotopy root, and let $g_n$ be the actual initial affine equation for the next canonical degree block, whose degree is positive. Define the actual last homotopy polynomial
--   $$h_n(t,X)=(1-t)g_n(X)+tp(X),\qquad \tau_i(t)=\operatorname{trunc}_{M+1}\rho_i(t).$$
--   The designated node computes the exact factor value
--   $$G_{\mathrm{value}}(x)=\left.h_n\bigl(t,\tau_0(t),\ldots,\tau_{n-1}(t)\bigr)\right|_{t=a}.$$
--
--   Both initial and target terms are evaluated at the computed truncation point. The result uses only original coefficient data and native indices, with no intermediate root, normalized coefficient or factor-value oracle assumed. These are the actual factors in the finite homotopy resultant product.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.5, printed p. 35 (PDF p. 37), and Lemmas 5.11–5.12, printed pp. 38–40 (PDF pp. 40–42), computing the actual last homotopy equation at truncated formal roots in the resultant product. https://arxiv.org/pdf/2602.17904. Implements this factor for the coefficient algorithm used in STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.canonical_homotopy_factor_evaluation
    (F m T d M a : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word)
    (pMag pSign pDen : Word × ℕ → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hPMag : ComputableTidilyInPolyTime pMag (encPair encBits encNat) encBits)
    (hPSign : ComputableTidilyInPolyTime pSign (encPair encBits encNat) encBits)
    (hPDen : ComputableTidilyInPolyTime pDen (encPair encBits encNat) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t))))
    (hPPositive : ∀ x t,0 < F (pDen (x,t))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+392596) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 182 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+2 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hDegrees : ∀ k : Fin (m x+1),degree (x,k.val) ≤ d x)
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (rho : Fin (m x+1) → PowerSeries ℚ) (p : MvPolynomial (Fin (m x+1)) ℚ),
        0 < degree (x,m x+1) →
        (∀ k,(V k).totalDegree ≤ d x) → p.totalDegree ≤ d x →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        (∀ t : Fin ((d x+2)^(m x+1)),
          (if (F (pSign (x,t.val))).testBit 0 then -(F (pMag (x,t.val)) : ℚ)
            else (F (pMag (x,t.val)) : ℚ))/(F (pDen (x,t.val)) : ℚ)=
              p.coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        (∀ k,PowerSeries.constantCoeff (rho k)=r k) →
        (∀ k,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          Polynomial.eval (a x : ℚ) (MvPolynomial.eval
            (fun i : Fin (m x+1)=>PowerSeries.trunc (M x+1) (rho i))
            ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
                (initialAffineSystemEquation (degreeInitialSet (fun k=>degree (x,k)) (m x+1)))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C p)) := by sorry
