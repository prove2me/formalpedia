-- Prove2me | Theorems.hex_53.hex_13.Thm_APSCounting893_Main_parametric_auxiliary_resultant_aps_criterion
-- name    : APSCounting893.Main.parametric_auxiliary_resultant_aps_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T12:12:16.030655+00:00
-- url     : https://prove2.me/theorems/53138e53-a55b-588c-8fe0-839fcb8a4326
-- title:
--   Exact APS test from the actual parametric resultant after deterministic joint packing
-- statement:
--   Let $K$ and $E$ be fields, with $E$ countable, and let $\iota:K[u]\hookrightarrow E$ be an injective ring homomorphism. Let $F=(f_0,\ldots,f_n)$ be a polynomial map with coefficients in $K[u]$, where $n>0$. Suppose every source-monomial coefficient of $F$ has $u$-degree at most $A$, each polynomial $\iota(f_j)$ has degree at most $D\ge2$, and its actual image closure over $\overline E$ has dimension $n$.
--
--   Set $N=2n+1$, let $e=(D,\ldots,D,2)$, and choose
--   $$
--   B>(A+N+2)\sum_{i=0}^{N}\prod_{j\ne i}e_j.
--   $$
--   In the actual auxiliary resultant, use the shear, line and separating-form coefficients
--   $$
--   c_i=u^{B^{i+1}},\qquad \alpha_i=u^{B^{n+i+1}},\qquad \lambda_j=u^{B^{2n+j+1}}.
--   $$
--   Writing this resultant as $\mathcal R(u,\epsilon,w,t,T)$, one has the exact equivalence
--   $$
--   0\in\overline{\iota(F)(\overline E^{\,n})}^{\mathrm{Zar}}
--   \iff
--   \left.\mathrm{TC}_{t}\mathrm{TC}_{w}\mathrm{TC}_{\epsilon}\mathcal R\right|_{\epsilon=w=t=T=0}=0\quad\text{in }K[u].
--   $$
--   The statement holds in every characteristic, including when $K$ is finite. It provides a deterministic specialization with one formal parameter and the four retained resultant variables.
-- source:
--   Derived deterministic joint-parameter version of Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 5.3 (printed p. 22), Lemma 6.2 (printed pp. 24–25), Lemma 6.5 (printed pp. 25–26) and Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.parametric_auxiliary_resultant_aps_criterion
    (K E : Type) [Field K] [Field E] [Countable E]
    (iota : Polynomial K →+* E) (hIota : Function.Injective iota) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial K)) (A D B : ℕ)
    (hA : ∀ j e,((F j).coeff e).natDegree≤A) (hn : 0<n) (hD : 2≤D)
    (hF : ∀ j,(MvPolynomial.map iota (F j)).totalDegree≤D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map iota (F j))))=
        ((n : ℕ∞) : WithBot ℕ∞))
    (hB : (A+(n+(n+1))+2)*
      (∑ i : Fin (n+(n+1)+1),∏ j∈Finset.univ.erase i,Fin.lastCases 2 (fun _ => D) j)<B) :
    (0 : Affine (AlgebraicClosure E) (n+1)) ∈ imageClosure (fun j =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map iota (F j))) ↔
    MvPolynomial.eval (fun _ : Fin 4 => (0:Polynomial K))
      (nestedTrailing [0,1,2] (auxiliaryResultant F
        (fun j : Fin n => Polynomial.X^(B^(j.val+1)))
        (fun j : Fin n => Polynomial.X^(B^(n+j.val+1)))
        (fun j : Fin (n+1) => Polynomial.X^(B^(n+n+j.val+1))) (fun _ => D)))=0 := by sorry
