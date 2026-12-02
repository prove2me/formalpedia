-- Prove2me | Theorems.hex_9c.hex_b6.Thm_APSCounting893_Main_parametric_auxiliary_resultant_degree
-- name    : APSCounting893.Main.parametric_auxiliary_resultant_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:55:47.815697+00:00
-- url     : https://prove2.me/theorems/9cb6c3f3-8e4f-5df8-8954-deae8b67cb98
-- title:
--   Joint degree bound for the actual resultant with polynomial parameter coefficients
-- statement:
--   Let $R$ be a nontrivial commutative ring and let $F=(f_0,\ldots,f_n)$ have coefficients in $R[u]$. Assume that every coefficient of every $f_j$, viewed as a polynomial in the source variables, has $u$-degree at most $A$. Let the shear, line and separating-form parameters $c,\alpha,\lambda$ be polynomials in $u$ of degree at most $B$.
--
--   Put $N=2n+1$ and choose positive homogenizing degrees $d_0,\ldots,d_{N-1}$. Write $e=(d_0,\ldots,d_{N-1},2)$ and let $\mathcal R$ be the actual normalized homogeneous auxiliary resultant from Sections 5–6. After identifying its coefficient variable $u$ with an additional polynomial variable, its joint degree satisfies
--   $$
--   \deg_{u,\epsilon,w,t,T}\mathcal R\le (A+B+N+1)\sum_{i=0}^{N}\prod_{j\ne i}e_j.
--   $$
--   This is a parametric version of the degree estimate used in the coefficient algorithm. It includes the degree already present in the original circuit coefficients and applies in arbitrary characteristic.
-- source:
--   Derived polynomial-parameter version of the actual resultant construction and degree estimate in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Eq. (5.4) (printed pp. 21–22) and Theorem 6.4 proof (printed pp. 25–26), with the coefficient-field extension in Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.parametric_auxiliary_resultant_degree
    (R : Type) [CommRing R] [Nontrivial R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial R))
    (c alpha : Fin n → Polynomial R) (lambda : Fin (n+1) → Polynomial R)
    (A B : ℕ) (hF : ∀ j e,((F j).coeff e).natDegree≤A)
    (hc : ∀ j,(c j).natDegree≤B) (ha : ∀ j,(alpha j).natDegree≤B)
    (hl : ∀ j,(lambda j).natDegree≤B) (d : Fin (n+(n+1)) → ℕ)
    (hd : ∀ i,0<d i) :
    ((MvPolynomial.eval₂Hom
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 5)))
      (fun i : Fin 4 => MvPolynomial.X i.succ)) (auxiliaryResultant F c alpha lambda d)).totalDegree≤
      (A+B+(n+(n+1))+1)*
        (∑ i : Fin (n+(n+1)+1),∏ j∈Finset.univ.erase i,Fin.lastCases 2 d j) := by sorry
