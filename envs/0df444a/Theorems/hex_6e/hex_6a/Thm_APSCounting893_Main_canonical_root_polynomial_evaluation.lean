-- Prove2me | Theorems.hex_6e.hex_6a.Thm_APSCounting893_Main_canonical_root_polynomial_evaluation
-- name    : APSCounting893.Main.canonical_root_polynomial_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:58:19.233382+00:00
-- url     : https://prove2.me/theorems/6e6a1a16-5170-43e8-9e44-013ce4471d41
-- title:
--   Actual polynomial evaluation at computed homotopy root truncations
-- statement:
--   Let the original target coefficient oracle $F$ have bit language at counting level $j$ and uniform exponential representation heights. Native polynomial-time data supply the canonical initial degrees, selected tuple, dimension $n=m+1$, common degree bound $d$, truncation order $M$, evaluation integer $a$, and boxed coefficients of both the homotopy target system $V$ and a further polynomial $p$. All queried coefficient denominators are positive.
--
--   There is one total positive-denominator oracle $G$, with uniform exponential heights, and a native point-address function such that
--   $$\operatorname{Bits}(G)\in C_{j+348196}P,\qquad G(1^{167}x)=F(x).$$
--   On valid inputs with $n+1\le|x|$, positive initial degrees bounded by $d$, and $\deg V_k,\deg p\le d$, let $\rho$ be the actual homotopy root with the selected canonical initial constant term. The point addresses give every coordinate
--   $$z_i=\bigl(\operatorname{trunc}_{M+1}\rho_i\bigr)(a),$$
--   and the designated polynomial-value node gives
--   $$p(z_0,\ldots,z_{n-1}).$$
--
--   The initial coordinates, normalized coefficients, root truncations and polynomial evaluation are all computed from the original coefficient data. The retained point nodes can also be used to evaluate the initial equation in the same resultant factor.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.11 for computed formal-root truncations and Lemma 5.12, printed pp. 38–40 (PDF pp. 40–42), evaluating the actual last homotopy equation at those truncations. Boxed polynomial evaluation implements Lemmas 3.1 and 3.4. https://arxiv.org/pdf/2602.17904. Supplies a factor-evaluation component for STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.canonical_root_polynomial_evaluation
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
    ∃ (G : Word → ℕ) (point : Word × ℕ → Word) (C D : ℕ),
      AtCHLevel (j+348196) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 167 true++x)=F x) ∧
      ComputableTidilyInPolyTime point (encPair encBits encNat) encBits ∧
      ∀ (x : Word) (hLength : m x+2 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hDegrees : ∀ k : Fin (m x+1),degree (x,k.val) ≤ d x)
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (rho : Fin (m x+1) → PowerSeries ℚ) (p : MvPolynomial (Fin (m x+1)) ℚ),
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
        (∀ i : Fin (m x+1),rationalNodeValue G (point (x,i.val))=
          Polynomial.eval (a x : ℚ) (PowerSeries.trunc (M x+1) (rho i))) ∧
        rationalNodeValue G (false::encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (m x+1)=>
            Polynomial.eval (a x : ℚ) (PowerSeries.trunc (M x+1) (rho i))) p := by sorry
