-- Prove2me | Theorems.hex_6d.hex_15.Thm_APSCounting893_Main_homotopy_resultant_parameter_degree
-- name    : APSCounting893.Main.homotopy_resultant_parameter_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:33:39.132478+00:00
-- url     : https://prove2.me/theorems/6d15918b-ee75-4161-8600-a04e6f302aa7
-- title:
--   Homotopy parameter degree of the actual normalized resultant
-- statement:
--   Let $R$ be a commutative ring and $d_0,\ldots,d_n$ positive integers. For polynomial systems $G,F$ in $n+1$ homogeneous-coordinate variables, form the actual parameter homotopy
--   $$H_i(t,X)=(1-t)G_i(X)+tF_i(X).$$
--   The normalized resultant, evaluated using the degree vector $d$, satisfies
--   $$\deg_t\operatorname{Res}_d(H)\le P,\qquad
--   P=\sum_{i=0}^n\prod_{j\ne i}d_j.$$
--   Here the degree of a zero polynomial is represented by its natural degree, zero.
--
--   This is the precision bound needed in the source's finite resultant computation: truncation to orders at most $P$ retains the entire resultant polynomial. The bound follows for the actual universal integer resultant over every commutative coefficient ring.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 4.2, printed p. 23 (PDF p. 25), and the parameter bound P used in Lemmas 5.11–5.12, printed pp. 38–40 (PDF pp. 40–42), https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib.Algebra.Polynomial.Degree.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.homotopy_resultant_parameter_degree {R : Type} [CommRing R] {n : ℕ}
    (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i)
    (G F : Fin (n+1) → MvPolynomial (Fin (n+1)) R) :
    (homogeneousResultant d (fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))).natDegree ≤
      ∑ i,∏ j∈Finset.univ.erase i,d j := by sorry
