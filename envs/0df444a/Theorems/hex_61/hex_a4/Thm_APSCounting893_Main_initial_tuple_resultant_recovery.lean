-- Prove2me | Theorems.hex_61.hex_a4.Thm_APSCounting893_Main_initial_tuple_resultant_recovery
-- name    : APSCounting893.Main.initial_tuple_resultant_recovery
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:58:49.371643+00:00
-- url     : https://prove2.me/theorems/61a45399-9081-5c7c-941b-657f485b0a88
-- title:
--   Actual finite resultant recovery indexed by selected initial tuples
-- statement:
--   Let $A_0,A_1,\ldots$ be pairwise disjoint finite rational sets, with $d_i=|A_i|>0$ for $i\le N$. Let the compatible homogeneous polynomial systems $F^{(j)}$ have component degrees $d_i$, and let $H^{(j)}=(1-t)G^{(j)}+tF^{(j)}$ be the actual initial homotopy.
--
--   There is an injective family of actual formal roots $\rho_{j,c}$, indexed by tuples $c\in\prod_{i<j}A_i$, with the prescribed initial coefficient-vector point and normalized last homogeneous coordinate one. Set
--   $$M=\sum_{i=0}^{N}\prod_{\substack{k=0\\k\ne i}}^{N}d_k.$$
--   The actual normalized resultant is recovered by
--   $$\operatorname{Res}(F^{(N)})
--   =\left.\operatorname{trunc}_{M+1}\left[
--   H^{(0)}_0(1)^{\prod_{k=1}^{N}d_k}
--   \prod_{j=0}^{N-1}
--   \left(\prod_{c\in\prod_{i=0}^{j}A_i}
--   H^{(j+1)}_{j+1}\!\left(
--   \operatorname{trunc}_{M+1}\rho_{j+1,c},1\right)\right)^{
--   \prod_{k=j+2}^{N}d_k}
--   \right]\right|_{t=1}.$$
--
--   The truncation outside the full product is retained. All formal roots are actual solutions of the homotopy and are indexed by explicit selected initial tuples. This connects finite root-truncation evaluation to the actual resultant, rather than assuming a factorization or root enumeration oracle.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemmas 5.6–5.7, printed pp. 35–36 (PDF pp. 37–38), for the actual root product and selected formal lifts, and Lemma 5.12, printed pp. 39–40 (PDF pp. 41–42), for finite-truncation recovery of the actual resultant. https://arxiv.org/pdf/2602.17904. The tuple-indexed identity connects the proved finite recovery theorem to uniform enumeration for Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.Card
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_tuple_resultant_recovery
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
    ∃ lift : (j : ℕ) → ((i : Fin j) → A i.val) → Fin j → PowerSeries ℚ,
      (∀ j c,(∀ i,PowerSeries.constantCoeff (lift j c i)=initialRootCoordinates (fun k=>c k) i) ∧
        ∀ i : Fin j,MvPolynomial.aeval (Fin.lastCases 1 (lift j c)) (H j i.castSucc)=0) ∧
      (∀ j,Function.Injective (lift j)) ∧
      homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
              (∏ k∈Finset.range N,(A (k+1)).card)*
            ∏ j∈Finset.range N,
              (∏ c : ((i : Fin (j+1)) → A i.val),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (j+1) c i)))
                (H (j+1) (Fin.last (j+1))))^
                  (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) :
                    Polynomial ℚ) : PowerSeries ℚ)) := by sorry
