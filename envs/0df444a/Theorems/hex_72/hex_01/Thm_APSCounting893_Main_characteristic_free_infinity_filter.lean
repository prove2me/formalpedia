-- Prove2me | Theorems.hex_72.hex_01.Thm_APSCounting893_Main_characteristic_free_infinity_filter
-- name    : APSCounting893.Main.characteristic_free_infinity_filter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:15:50.316278+00:00
-- url     : https://prove2.me/theorems/720176aa-53f1-5a8b-a4d2-03525744a38d
-- title:
--   The auxiliary trailing coefficient discards infinity factors in every characteristic
-- statement:
--   Let K be a field and let S index a finite family of nonzero projective representatives $z_i=(z_{i0},\ldots,z_{iN})$. Choose values $a_i\in K$ and nonnegative integer multiplicities $M_i$, and put
--   $$
--   H_i(w,T)=Tz_{i0}^2-z_{i0}a_i+\sum_{j=1}^Nw^jz_{ij}^2.
--   $$
--   Then there is a nonzero scalar c in K such that
--   $$
--   \operatorname{TC}_w\prod_{i\in S}H_i(w,T)^{M_i}
--   =c\prod_{\substack{i\in S\\z_{i0}\ne0}}(T-a_i/z_{i0})^{M_i}.
--   $$
--   This equation retains every affine factor with its multiplicity. Points at infinity contribute only a nonzero scalar after the trailing operation. It applies in arbitrary characteristic, including characteristic two. In the APS construction $a_i$ is the separating linear form evaluated on the output coordinates of the representative.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 5.1, equation (5.2), explanation preceding Lemma 5.2, and equation (5.4), printed p. 21; positive-characteristic interpretation in Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main MvPolynomial Classical

theorem APSCounting893.Main.characteristic_free_infinity_filter {K ι : Type} [Field K] (N : ℕ)
    (S : Finset ι) (z : ι → Fin (N+1) → K) (a : ι → K) (mu : ι → ℕ)
    (hZ : ∀ i∈S,z i≠0) :
    ∃ c : K,c≠0 ∧
      trailingCoefficient (0:Fin 2) (∏ i∈S,
        (X 1*C (z i 0^2)-C (z i 0*a i)+
          ∑ j:Fin N,X 0^(j.val+1)*C (z i j.succ^2))^mu i)=
      C c*∏ i∈S.filter (fun i=>z i 0≠0),(X 1-C (a i/z i 0))^mu i := by sorry
