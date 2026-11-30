-- Prove2me | Theorems.hex_69.hex_eb.Thm_APSCounting893_Main_actual_homotopy_product_packets
-- name    : APSCounting893.Main.actual_homotopy_product_packets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:38:43.392133+00:00
-- url     : https://prove2.me/theorems/69ebfbfa-cffb-500c-9b62-ed86b33f938a
-- title:
--   Actual homotopy product packets from original coefficient tables
-- statement:
--   Suppose a natural-number oracle $F$ gives the actual boxed coefficients of a family of affine target systems
--   $$P_s:\mathbb A^s\longrightarrow\mathbb A^{s+1},\qquad 0\le s\le N,$$
--   with degree at most $d$. Its bit language is at counting level $j$, with uniform exponential representation heights, and every queried coefficient denominator is positive. The dimension, truncation order and positive canonical initial degrees are native polynomial-time data, with $d_i\le d$ and $N+1\le|x|$.
--
--   There is one positive oracle $G$, with uniform exponential heights and native base/factor addresses, such that
--   $$\operatorname{Bits}(G)\in C_{j+410358}P,\qquad G(1^{189}x)=F(x).$$
--   For every actual formal homotopy root $\rho_{s,t}$ with the canonical selected initial constant term, its packets at every positive integer $a$ give the actual base value
--   $$\left.(1-t+t[P_{0,0}]_0)\right|_{t=a}$$
--   and every actual last-equation factor
--   $$\left.h_{s+1,s+1}\bigl(t,\operatorname{trunc}_{M+1}\rho_{s+1,t_0}(t)\bigr)\right|_{t=a}.$$
--   Here $t_0$ is the mixed-radix tuple code, and the last equation is $(1-t)g_{s+1}+tP_{s+1,s+1}$.
--
--   The construction computes these values from the original coefficient table. Initial roots, inverse Jacobians, normalized coefficients and formal-root truncations are internal computed quantities. This supplies all value packets used by the finite-product coefficient and truncation algorithm.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definitions 5.5 and 5.8 and Lemmas 5.10–5.12, printed pp. 35–40 (PDF pp. 37–42): the circuit computes the base homotopy scalar and each last-equation factor on the actual selected formal roots from the original coefficient inputs. https://arxiv.org/pdf/2602.17904. Completes these packets for the resultant coefficient construction used in STOC 2027 submission #893 Theorem 6.4.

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

theorem APSCounting893.Main.actual_homotopy_product_packets
    (F N d M : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × (ℕ × ℕ)) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDenPositive : ∀ x s k t,0 < F (den (x,(s,(k,t))))) :
    ∃ (G : Word → ℕ) (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (C D : ℕ),
      AtCHLevel (j+410358) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 189 true++x)=F x) ∧
      ComputableTidilyInPolyTime base encBits encBits ∧
      ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (x : Word) (P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ)
        (rho : (s : ℕ) → ℕ → Fin s → PowerSeries ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        (∀ k,k ≤ N x → degree (x,k) ≤ d x) →
        (∀ s,s ≤ N x → ∀ k,(P s k).totalDegree ≤ d x) →
        (∀ (s : ℕ),s ≤ N x → ∀ (k : Fin (s+1)) (t : Fin ((d x+2)^s)),
          (if (F (sign (x,(s,(k.val,t.val))))).testBit 0 then
            -(F (mag (x,(s,(k.val,t.val)))) : ℚ) else (F (mag (x,(s,(k.val,t.val)))) : ℚ))/
            (F (den (x,(s,(k.val,t.val)))) : ℚ)=
              (P s k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        (∀ s,0 < s → s ≤ N x → ∀ t (ht : t < ∏ i : Fin s,degree (x,i.val)),
          let u:=(finPiFinEquiv (n:=fun k : Fin s=>degree (x,k.val))).symm ⟨t,ht⟩
          (∀ k,PowerSeries.constantCoeff (rho s t k)=initialRootCoordinates (fun l : Fin s=>
            ((degreeOffset (fun a=>degree (x,a)) l.val+(u l).val+1 : ℕ) : ℚ)) k) ∧
          ∀ k : Fin s,MvPolynomial.aeval (rho s t)
            ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
                (initialAffineSystemEquation (degreeInitialSet (fun a=>degree (x,a)) k.val))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P s k.castSucc))=0) →
        ∀ v : ℕ,
          let y:=frame x++v.bits
          rationalNodeValue G (base y)=
            Polynomial.eval ((v : ℚ)+1) (1-Polynomial.X+Polynomial.X*Polynomial.C ((P 0 0).coeff 0)) ∧
          ∀ s,s < N x → ∀ t,t < (∏ i : Fin (s+1),degree (x,i.val)) →
            rationalNodeValue G (factor (y,(s,t)))=
              Polynomial.eval ((v : ℚ)+1) (MvPolynomial.eval
                (fun i : Fin (s+1)=>PowerSeries.trunc (M x+1) (rho (s+1) t i))
                ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
                    (initialAffineSystemEquation (degreeInitialSet (fun a=>degree (x,a)) (s+1)))+
                  MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P (s+1) (Fin.last (s+1))))) := by sorry
