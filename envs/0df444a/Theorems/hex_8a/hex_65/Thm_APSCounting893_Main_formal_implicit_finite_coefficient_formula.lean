-- Prove2me | Theorems.hex_8a.hex_65.Thm_APSCounting893_Main_formal_implicit_finite_coefficient_formula
-- name    : APSCounting893.Main.formal_implicit_finite_coefficient_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:56:32.294531+00:00
-- url     : https://prove2.me/theorems/8a6588d7-bdba-5ea0-bd6e-36d631af70ba
-- title:
--   Finite formal-series implicit coefficient formula
-- statement:
--   Let $R$ be a commutative $\mathbb Q$-algebra. Let $P_i(t,X)\in R[[t]][X_1,\ldots,X_n]$, and let $\rho(t)\in R[[t]]^n$ satisfy
--   $$H_i(t,\rho(t))=0,\qquad H_i(t,X)=X_i+tP_i(t,X).$$
--   Write
--   $$\Delta(t,X)=\det\left(\frac{\partial H_i}{\partial X_j}\right)_{i,j}.$$
--   For every $q\in R[[t]][X_1,\ldots,X_n]$ and every $k\in\mathbb N$,
--   $$[t^k]q(t,\rho(t))=[t^k]\sum_{b\in\{0,\ldots,k\}^{n}}(-t)^{|b|}[X^b]\left(q(t,X)\Delta(t,X)\prod_{i=1}^nP_i(t,X)^{b_i}\right).$$
--   The coefficients of the finitely many monomials in each input polynomial may themselves be arbitrary formal power series. The statement includes the empty-variable case.
--
--   This is formal implicit inversion for systems that equal the coordinate system modulo the parameter. Taking $q=X_i$ extracts a root coefficient through finite polynomial coefficient operations. It is the parameter-divisible step used after weighted rescaling of a normalized system in the resultant construction.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.8 and Lemma 5.9, printed p. 36 (PDF p. 38), https://arxiv.org/pdf/2602.17904; formal coefficient-extraction inversion for the case H-X divisible by the parameter, with arbitrary test polynomial q. Derived through finite nilpotent truncations and the residue method of Guoce Xin, arXiv:math/0409190, Theorem 3.7 p. 10 and Lemmas 3.10–3.14 pp. 10–12, https://arxiv.org/pdf/math/0409190. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Rat.Cast.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.formal_implicit_finite_coefficient_formula {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) (PowerSeries R)) (rho : Fin n → PowerSeries R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C PowerSeries.X*P i)=0)
    (q : MvPolynomial (Fin n) (PowerSeries R)) (k : ℕ) :
    PowerSeries.coeff k (MvPolynomial.aeval rho q)=
      PowerSeries.coeff k
        (∑ b : Fin n → Fin (k+1),(-PowerSeries.X)^(∑ j : Fin n,(b j).val)*
          (q*(Matrix.of (fun i j : Fin n=>
            MvPolynomial.pderiv j (MvPolynomial.X i+MvPolynomial.C PowerSeries.X*P i))).det*
            ∏ j : Fin n,P j^(b j).val).coeff
              (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                (by intro j hj;exact Finset.mem_univ j))) := by sorry
