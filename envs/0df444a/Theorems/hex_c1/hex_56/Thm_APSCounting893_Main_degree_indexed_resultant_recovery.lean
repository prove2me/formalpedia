-- Prove2me | Theorems.hex_c1.hex_56.Thm_APSCounting893_Main_degree_indexed_resultant_recovery
-- name    : APSCounting893.Main.degree_indexed_resultant_recovery
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:22:56.175896+00:00
-- url     : https://prove2.me/theorems/c156a6c4-5b9c-508b-b496-01acbe1fa2a5
-- title:
--   Actual resultant recovery with binary-indexed initial roots
-- statement:
--   Let $F^{(j)}$ be compatible homogeneous systems with positive degrees $d_i$, and let $A_i=\{e_i+1,\ldots,e_i+d_i\}$, where $e_i=\sum_{k<i}d_k$. Form the actual homotopies $H^{(j)}=(1-t)G^{(j)}+tF^{(j)}$ using these initial sets, and put
--   $$M=\sum_{i=0}^N\prod_{k\ne i}d_k.$$
--   There are injectively indexed actual formal homotopy roots $\rho_{j,t}$, for $0\le t<\prod_{i<j}d_i$. Their constant terms are the coefficient-vector roots determined by the actual mixed-radix selected integers $e_i+a_i(t)+1$.
--
--   The homogeneous resultant of $F^{(N)}$ is obtained from the actual homotopy product: its initial scalar factor, multiplied by the product over $j<N$ and every integer tuple code $t<\prod_{i\le j}d_i$ of the last homotopy equation evaluated at the degree-$M$ root truncations, with the prescribed suffix-degree multiplicities. Precisely,
--   $$\operatorname{Res}(F^{(N)})=\left[\operatorname{trunc}_{M+1}\!\left(H^{(0)}_0(1)^{\prod_{k=1}^N d_k}\prod_{j=0}^{N-1}\prod_{t<\prod_{i\le j}d_i}H^{(j+1)}_{j+1}(\operatorname{trunc}_{M+1}\rho_{j+1,t},1)^{\prod_{k=j+2}^N d_k}\right)\right]_{t=1}.$$
--
--   The outer truncation precedes evaluation at one. All roots are actual formal solutions and have the explicitly indexed canonical constant terms. This connects the algebraic resultant identity to the finite integer loops in the uniform algorithm.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemmas 5.2 and 5.4 for the canonical initial roots, Definition 5.5 and Lemma 5.6 for the homotopy product, and Lemma 5.12 for finite truncation and evaluation at one, printed pp. 33–35 and 39–40 (PDF pp. 35–37 and 41–42). https://arxiv.org/pdf/2602.17904. Supplies the actual finite product used in Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.degree_indexed_resultant_recovery
    (d : ℕ → ℕ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hDegree : ∀ i,i ≤ N → 0 < d i)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (d i.val))
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C ((∏ k∈degreeInitialSet d i.val,
          ∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    let M : ℕ:=∑ i : Fin (N+1),∏ k∈Finset.univ.erase i,d k.val
    ∃ lift : (j : ℕ) → Fin (∏ i : Fin j,d i.val) → Fin j → PowerSeries ℚ,
      (∀ j t,
        (∀ i,PowerSeries.constantCoeff (lift j t i)=
          initialRootCoordinates (fun k=>((degreeOffset d k.val+
            ((finPiFinEquiv (n:=fun a : Fin j=>d a.val)).symm t k).val+1 : ℕ) : ℚ)) i) ∧
        ∀ i : Fin j,MvPolynomial.aeval (Fin.lastCases 1 (lift j t)) (H j i.castSucc)=0) ∧
      (∀ j,Function.Injective (lift j)) ∧
      homogeneousResultant (fun i : Fin (N+1)=>d i.val) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
              (∏ k∈Finset.range N,d (k+1))*
            ∏ j∈Finset.range N,
              (∏ t : Fin (∏ i : Fin (j+1),d i.val),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (j+1) t i)))
                (H (j+1) (Fin.last (j+1))))^
                  (∏ k∈Finset.Ico (j+2) (N+1),d k) :
                    Polynomial ℚ) : PowerSeries ℚ)) := by sorry
