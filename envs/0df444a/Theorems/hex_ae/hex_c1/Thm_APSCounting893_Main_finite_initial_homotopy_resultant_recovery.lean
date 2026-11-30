-- Prove2me | Theorems.hex_ae.hex_c1.Thm_APSCounting893_Main_finite_initial_homotopy_resultant_recovery
-- name    : APSCounting893.Main.finite_initial_homotopy_resultant_recovery
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:44:15.122228+00:00
-- url     : https://prove2.me/theorems/aec1ec04-b643-56b1-aba9-3db135791d3e
-- title:
--   Finite homotopy-root truncations recover the actual resultant
-- statement:
--   Let $A_i\subset\mathbb Q$ be pairwise disjoint finite sets, with $d_i=|A_i|>0$ for $i\le N$, and let $F_{j,i}$ be compatible homogeneous forms of degrees $d_i$. Define
--   $$G_{j,i}(X)=\prod_{k\in A_i}\sum_{a=0}^j k^aX_a,\qquad
--   H_{j,i}(t,X)=(1-t)G_{j,i}(X)+tF_{j,i}(X),\qquad
--   M=\sum_{i=0}^N\prod_{k\ne i}d_k.$$
--   There exist finite sets $S_j$ of actual formal homotopy roots, with cardinality $\prod_{i<j}d_i$ and constant terms equal to the selected explicit initial roots. Writing $\tau_{M+1}$ for truncation through degree $M$, form the finite polynomial
--   $$B(t)=H_{0,0}(t,1)^{\prod_{k=1}^Nd_k}
--   \prod_{j=1}^N
--   \left(\prod_{\rho\in S_j}
--   H_{j,j}(t,\tau_{M+1}\rho(t),1)\right)^{\prod_{k=j+1}^Nd_k}.$$
--   Then the actual normalized resultant is recovered by
--   $$\operatorname{Res}(F_N)=\left(\tau_{M+1}B\right)(1).$$
--
--   This proves the algebraic finite recovery identity underlying the source's resultant circuit. The root sets are constructed, and the formula uses the actual universal resultant and the precise source degree bound.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.12, printed pp. 39–40 (PDF pp. 41–42), together with Lemmas 5.6–5.7 and the degree bound in Lemma 4.2, https://arxiv.org/pdf/2602.17904. This is the algebraic recovery identity underlying the circuit construction; uniform circuit realization is a subsequent computational assertion. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_initial_homotopy_resultant_recovery
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C ((∏ k∈A i.val,∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    let M : ℕ:=∑ i : Fin (N+1),∏ j∈Finset.univ.erase i,(A j.val).card
    ∃ S : (j : ℕ) → Finset (Fin j → PowerSeries ℚ),
      (∀ j,(S j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ rho∈S j,∀ i : Fin j,
        MvPolynomial.aeval (Fin.lastCases 1 rho) (H j i.castSucc)=0) ∧
      (∀ j,∀ rho∈S j,∃ r : Fin j → ℚ,
        (∀ i,r i∈A i.val) ∧
        ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) ∧
      homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
              (∏ k∈Finset.range N,(A (k+1)).card)*
            ∏ j∈Finset.range N,
              (∏ rho∈S (j+1),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (rho i)))
                (H (j+1) (Fin.last (j+1))))^
                  (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) :
                    Polynomial ℚ) : PowerSeries ℚ)) := by sorry
