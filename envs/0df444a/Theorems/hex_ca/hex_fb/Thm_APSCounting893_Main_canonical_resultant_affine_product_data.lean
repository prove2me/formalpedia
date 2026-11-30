-- Prove2me | Theorems.hex_ca.hex_fb.Thm_APSCounting893_Main_canonical_resultant_affine_product_data
-- name    : APSCounting893.Main.canonical_resultant_affine_product_data
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:44:41.820337+00:00
-- url     : https://prove2.me/theorems/cafb0941-d747-5077-834c-9d9e1a431c08
-- title:
--   Actual affine product data recovering the canonical homogeneous resultant
-- statement:
--   Let $F^{(s)}$ be compatible homogeneous polynomial systems over the rationals with positive degrees $d_i\le D$, and let $P_s$ be their actual affine systems obtained by setting the last coordinate to one. Put
--   $$M=\sum_{i=0}^N\prod_{k\ne i}d_k.$$
--   There is a total family of actual formal homotopy roots $\rho_{s,t}$, indexed on valid tuple codes by the canonical mixed-radix selected initial roots. They satisfy the first $s$ affine homotopy equations and have the prescribed initial constant terms. Every affine target polynomial has total degree at most $D$.
--
--   Let
--   $$b(t)=1-t+t[P_{0,0}]_0,\qquad
--   f_{s,t_0}(t)=h_{s+1,s+1}\bigl(t,\operatorname{trunc}_{M+1}\rho_{s+1,t_0}(t)\bigr).$$
--   Then $\deg b\le1$ and $\deg f_{s,t_0}\le MD+1$ on the actual tuple ranges. With the actual prefix tuple counts and suffix multiplicities,
--   $$\operatorname{Res}(F^{(N)})=
--   \left.\operatorname{trunc}_{M+1}\left(
--   b^{\prod_{i=1}^N d_i}
--   \prod_{s=0}^{N-1}\left(\prod_{t_0<\prod_{i=0}^s d_i}f_{s,t_0}\right)^{\prod_{i=s+2}^N d_i}
--   \right)\right|_{t=1}.$$
--
--   All roots and factors are actual mathematical objects, and the resultant identity follows from the proved homogeneous product identity and dehomogenization. This supplies the full semantic data needed to apply the computed finite-product evaluator.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.5 and Lemmas 5.6–5.7, printed pp. 35–36 (PDF pp. 37–38), and Lemma 5.12, printed pp. 39–40 (PDF pp. 41–42), passing from actual homogeneous homotopy factors to affine root truncations and recovering the resultant after outer truncation and evaluation at one. https://arxiv.org/pdf/2602.17904. Supplies the actual affine semantic data for the coefficient construction used in STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.canonical_resultant_affine_product_data
    (d : ℕ → ℕ) (N D : ℕ)
    (F : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) ℚ)
    (hPositive : ∀ k,k ≤ N → 0 < d k)
    (hBound : ∀ k,k ≤ N → d k ≤ D)
    (hF : ∀ s,s ≤ N → ∀ k,(F s k).IsHomogeneous (d k.val))
    (hRestrict : ∀ s,s < N → ∀ k : Fin (s+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (s+1)) (F (s+1) k.castSucc)=F s k) :
    let P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ:=fun s k=>
      MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (F s k)
    let M : ℕ:=∑ i : Fin (N+1),∏ k∈Finset.univ.erase i,d k.val
    ∃ rho : (s : ℕ) → ℕ → Fin s → PowerSeries ℚ,
      (∀ s,0 < s → s ≤ N → ∀ t (ht : t < ∏ i : Fin s,d i.val),
        let u:=(finPiFinEquiv (n:=fun k : Fin s=>d k.val)).symm ⟨t,ht⟩
        (∀ k,PowerSeries.constantCoeff (rho s t k)=initialRootCoordinates (fun l : Fin s=>
          ((degreeOffset d l.val+(u l).val+1 : ℕ) : ℚ)) k) ∧
        ∀ k : Fin s,MvPolynomial.aeval (rho s t)
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
              (initialAffineSystemEquation (degreeInitialSet d k.val))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P s k.castSucc))=0) ∧
      (∀ s,s ≤ N → ∀ k,(P s k).totalDegree ≤ D) ∧
      let b : Polynomial ℚ:=1-Polynomial.X+Polynomial.X*Polynomial.C ((P 0 0).coeff 0)
      let f : ℕ → ℕ → Polynomial ℚ:=fun s t=>MvPolynomial.eval
        (fun i : Fin (s+1)=>PowerSeries.trunc (M+1) (rho (s+1) t i))
        ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
            (initialAffineSystemEquation (degreeInitialSet d (s+1)))+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P (s+1) (Fin.last (s+1))))
      b.natDegree ≤ 1 ∧
      (∀ s,s < N → ∀ t,t < (∏ i : Fin (s+1),d i.val) → (f s t).natDegree ≤ M*D+1) ∧
      homogeneousResultant (fun i : Fin (N+1)=>d i.val) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          ((b^(∏ k∈Finset.range N,d (k+1))*
            ∏ s∈Finset.range N,
              (∏ t : Fin (∏ i : Fin (s+1),d i.val),f s t.val)^
                (∏ k∈Finset.Ico (s+2) (N+1),d k) : Polynomial ℚ) : PowerSeries ℚ)) := by sorry
