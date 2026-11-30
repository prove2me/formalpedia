-- Prove2me | Theorems.hex_ca.hex_d0.Thm_APSCounting893_Main_canonical_normalization_packets
-- name    : APSCounting893.Main.canonical_normalization_packets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:35:48.112934+00:00
-- url     : https://prove2.me/theorems/cad0a4fe-c7c7-5695-862d-cf05c38b8a85
-- title:
--   Computed canonical normalization packets from original polynomial coefficients
-- statement:
--   Suppose $F$ has its bit language at counting level $j$, with uniform exponential representation heights. The dimension $n=m+1$, degree bounds, positive initial degrees, selected mixed-radix tuple, requested normalized equation index and addresses of the actual boxed target coefficients are ordinary polynomial-time data. Queried target coefficient denominators are positive.
--
--   There is one total oracle $G$, with positive rational-node denominators and uniform exponential heights, and four ordinary polynomial-time packet-address functions, such that
--   $$\operatorname{Bits}(G)\in C_{j+144079}P,\qquad G(1^{71}x)=F(x).$$
--   For valid inputs with $n\le|x|$, let $A_k$ be the canonical degree blocks, $r$ the actual selected initial root and $J$ its actual initial Jacobian. For every nonnegative interpolation index $v$, put
--   $$t=v+1,\qquad z_l=t^{(d+2)^{l+1}}.$$
--   The four packet families give exactly
--   $$ (J^{-1})_{ik},\qquad g_k(z+r),\qquad f_k(z+r),\qquad t.$$
--
--   Every quantity is computed from the native degree and tuple data and the original boxed target coefficients. This supplies all data required by the actual shifted and scaled homotopy, without assuming a root, inverse-Jacobian or polynomial-value oracle.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.4 for the initial root and inverse Jacobian, and Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), constructing the actual shifted system and matrix-vector normalization. Lemmas 3.3–3.4 supply the coefficient-interpolation grid. https://arxiv.org/pdf/2602.17904. Implements these packets for the resultant coefficient construction used in STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.canonical_normalization_packets
    (F m T I d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (inverse initial target : Word × ℕ → Word) (time : Word → Word) (C D : ℕ),
      AtCHLevel (j+144079) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 71 true++x)=F x) ∧
      ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits ∧
      ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits ∧
      ComputableTidilyInPolyTime target (encPair encBits encNat) encBits ∧
      ComputableTidilyInPolyTime time encBits encBits ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (i : Fin (m x+1)),I x=i.val →
        (∀ k e,e ∈ (V k).support → ∀ l,e l < d x+2) →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun k l=>
          MvPolynomial.eval r (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))
        ∀ v : ℕ,
          let y:=frame x++v.bits
          let z : Fin (m x+1) → ℚ:=fun k=>((v : ℚ)+1)^((d x+2)^(k.val+1))
          (∀ k : Fin (m x+1),rationalNodeValue G (inverse (y,k.val))=J⁻¹ i k) ∧
          (∀ k : Fin (m x+1),rationalNodeValue G (initial (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (initialAffineSystemEquation (A k))) ∧
          (∀ k : Fin (m x+1),rationalNodeValue G (target (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (V k)) ∧
          rationalNodeValue G (time y)=(v : ℚ)+1 := by sorry
