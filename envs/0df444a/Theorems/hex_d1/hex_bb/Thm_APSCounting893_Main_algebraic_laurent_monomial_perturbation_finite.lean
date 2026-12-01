-- Prove2me | Theorems.hex_d1.hex_bb.Thm_APSCounting893_Main_algebraic_laurent_monomial_perturbation_finite
-- name    : APSCounting893.Main.algebraic_laurent_monomial_perturbation_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:14:27.678558+00:00
-- url     : https://prove2.me/theorems/d1bb1c8d-2be7-56ab-a0f3-482481afded6
-- title:
--   Finiteness of monomial perturbations over the actual algebraic Laurent closure
-- statement:
--   Let K be an algebraically closed field, let E be the actual algebraic closure of K((t)), and fix any extension of the t-adic valuation with the stated residue data. For a square polynomial system $f_1,\ldots,f_N$ over K and positive integers $d_i\ge\deg f_i$, the perturbed system has finitely many solutions in E:
--   $$
--   \left\{x\in E^N:\ f_i(x)+t x_i^{d_i}=0\text{ for every }i\right\}\quad\text{is finite}.
--   $$
--   There is no restriction on the characteristic or on its relation to the exponents, and no separability hypothesis. This is the finiteness property of the actual perturbation used before taking projective limits and residue factors in the APS resultant argument.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 5.1, monomial perturbation (5.1) and Lemma 5.2, printed p. 21, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Andrews–Garg–Schost, arXiv:2602.17904, Section 4.2, Definition 4.5 and Lemma 4.6, printed pp. 24–25, https://arxiv.org/pdf/2602.17904.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.algebraic_laurent_monomial_perturbation_finite (K : Type) [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (n : ℕ) (d : Fin (n+1) → ℕ)
    (hd : ∀ i,0<d i) (f : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hDegree : ∀ i,(f i).totalDegree≤d i) :
    {x : Fin (n+1) → AlgebraicLaurentField K | ∀ i,MvPolynomial.eval x
      (MvPolynomial.map (LaurentValuationData.constantEmbedding K) (f i)+
        MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i)=0}.Finite := by sorry
