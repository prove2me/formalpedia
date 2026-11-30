-- Prove2me | Theorems.hex_bf.hex_95.Thm_APSCounting893_Main_resultant_input_form_coefficients
-- name    : APSCounting893.Main.resultant_input_form_coefficients
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:13:29.893754+00:00
-- url     : https://prove2.me/theorems/bf951feb-492d-59ec-833a-579ad3df4f1b
-- title:
--   Exact coefficient formulas for the actual resultant input forms
-- statement:
--   Let $F=(f_1,\ldots,f_{n+1})$ be the reduced polynomial map, let $c,\alpha,\lambda$ be the line and separating-form coefficients, and write $z=(x,y)$ and $N=2n+1$. For a homogeneous exponent $a$, let $b$ be its nonhomogenizing tail. The actual perturbed equation satisfies
--   $$[Z^a]\widehat G_i=\mathbf1_{a_0=d_i-|b|}[z^b]g_i+\mathbf1_{a=d_i\mathbf e_i}\epsilon.$$
--   The affine coefficients on the right are explicitly determined by the source equations. A graph equation $g_j=y_j-f_j(x)$ has coefficient
--   $$[z^b]g_j=\mathbf1_{b=\mathbf e_{y_j}}-\mathbf1_{b_y=0}[x^{b_x}]f_j.$$
--   A line equation $y_j-c_jy_{n+1}-\alpha_jt$ has the corresponding three sparse coefficients, with contributions $1$, $-c_j$ and $-\alpha_jt$ at its two linear monomials and constant monomial.
--
--   The separating quadratic form has coefficient
--   $$[Z^a]H_{T,w}=\mathbf1_{a=2\mathbf e_0}T-\sum_{j=1}^{n+1}\mathbf1_{a=\mathbf e_0+\mathbf e_{y_j}}\lambda_j+\sum_{j=1}^{N}\mathbf1_{a=2\mathbf e_j}w^j.$$
--   These identities are for the actual polynomials used by the resultant definition, including every unsuccessful sampled choice. They reduce input-form coefficient access to original output coefficients, sampled scalars and explicit exponent tests.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 4.1, printed/PDF p. 17, equation (4.1); Section 4.3, p. 20, equation (4.4); Section 5.1, p. 21, perturbation definition and equations (5.2)–(5.3); and Theorem 6.4, pp. 25–26, input-coefficient oracle step; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The coefficient identities are derived from the displayed definitions.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.resultant_input_form_coefficients :
    (∀ (F : RawMap) (c alpha : Affine ℂ F.n)
    (degrees : Fin (F.n+(F.n+1)) → ℕ) (i : Fin (F.n+(F.n+1)))
    (a : Fin (F.n+(F.n+1)+1) →₀ ℕ) (b : Fin (F.n+(F.n+1)) →₀ ℕ) (e : Fin F.n →₀ ℕ)
    (hb : ∀ j,b j=a j.succ) (he : ∀ j,e j=b (j.castAdd (F.n+1))),
    (perturbedEquation F c alpha degrees i).coeff a=
      (if a 0=degrees i-b.sum (fun _ k=>k) then
        Fin.addCases
          (fun j : Fin (F.n+1)=>
            (if Finsupp.single (j.natAdd F.n) 1=b then 1 else 0)-
            (if ∀ k : Fin (F.n+1),b (k.natAdd F.n)=0 then MvPolynomial.C ((F.F j).coeff e) else 0))
          (fun j : Fin F.n=>
            (if Finsupp.single (j.castSucc.natAdd F.n) 1=b then 1 else 0)-
            (if Finsupp.single ((Fin.last F.n).natAdd F.n) 1=b then MvPolynomial.C (c j) else 0)-
            (if 0=b then MvPolynomial.C (alpha j)*MvPolynomial.X 2 else 0))
          (Fin.cast (Nat.add_comm _ _) i)
        else 0)+
      (if Finsupp.single i.succ (degrees i)=a then MvPolynomial.X 0 else 0)) ∧
    (∀ (F : RawMap) (lambda : Affine ℂ (F.n+1))
    (a : Fin (F.n+(F.n+1)+1) →₀ ℕ),
    (HForm F lambda).coeff a=
      (if Finsupp.single 0 2=a then MvPolynomial.X 3 else 0)-
      (∑ j : Fin (F.n+1),
        if Finsupp.single 0 1+Finsupp.single (j.natAdd F.n).succ 1=a
        then MvPolynomial.C (lambda j) else 0)+
      (∑ j : Fin (F.n+(F.n+1)),
        if Finsupp.single j.succ 2=a then MvPolynomial.X 1^(j.val+1) else 0)) := by sorry
