-- Prove2me | Theorems.hex_7c.hex_76.Thm_APSCounting893_Main_original_homogeneous_resultant_evaluation
-- name    : APSCounting893.Main.original_homogeneous_resultant_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:13:06.767248+00:00
-- url     : https://prove2.me/theorems/7c76f663-d11e-5f9a-9bd4-27c57717cbfc
-- title:
--   Actual homogeneous resultant evaluation using only the original homogeneous coefficient table
-- statement:
--   Let a natural-number oracle $F$ have its bit language at counting level $j$ and uniform exponential representation heights. Ordinary polynomial-time machines supply a dimension $N$, a common bound $d$, individual degrees $d_k$, and addresses of the magnitude, sign and positive-denominator slots of the original homogeneous coefficient table.
--
--   There is one total positive oracle $G$ with uniform exponential representation heights such that
--   $$\operatorname{Bits}(G)\in C_{j+442512}P,\qquad G(1^{204}x)=F(x).$$
--   On inputs with $N+1\le|x|$, positive degrees $d_k\le d$, and actual homogeneous forms $U_0,\ldots,U_N$ over the rationals of those degrees, suppose the original table gives their actual coefficients in the coordinate box of radix $d+2$. Then the designated output node is
--   $$v_G(x)=\operatorname{Res}_{d_0,\ldots,d_N}(U_0,\ldots,U_N).$$
--
--   All compatible recursive prefix systems and their affine coefficient tables are constructed internally from the original homogeneous forms. The root, factor and product computations are supplied by the proved actual resultant evaluator. No separate prefix-coefficient, compatibility, root or factorization oracle is assumed.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Section 5, printed p. 31 (PDF p. 33), the prefix forms F_(i,j) and affine forms f_(i,j); Lemmas 5.4–5.12 and Corollary 5.13, printed pp. 34–41 (PDF pp. 36–43), actual homogeneous resultant computation from coefficient inputs. https://arxiv.org/pdf/2602.17904. This is the original homogeneous coefficient-table interface for STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.original_homogeneous_resultant_evaluation
    (F N d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat encNat)) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat encNat)) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat encNat)) encBits)
    (hDenPositive : ∀ x k t,0 < F (den (x,(k,t)))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+442512) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 204 true++x)=F x) ∧
      ∀ (x : Word) (U : Fin (N x+1) → MvPolynomial (Fin (N x+1)) ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        (∀ k,k ≤ N x → degree (x,k) ≤ d x) →
        (∀ k,(U k).IsHomogeneous (degree (x,k.val))) →
        (∀ (k : Fin (N x+1)) (t : Fin ((d x+2)^(N x+1))),
          (if (F (sign (x,(k.val,t.val)))).testBit 0 then
            -(F (mag (x,(k.val,t.val))) : ℚ) else (F (mag (x,(k.val,t.val))) : ℚ))/
            (F (den (x,(k.val,t.val))) : ℚ)=
              (U k).coeff (Finsupp.equivFunOnFinite.symm
                (fun i=>t.val/(d x+2)^i.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          homogeneousResultant (fun k : Fin (N x+1)=>degree (x,k.val)) U := by sorry
