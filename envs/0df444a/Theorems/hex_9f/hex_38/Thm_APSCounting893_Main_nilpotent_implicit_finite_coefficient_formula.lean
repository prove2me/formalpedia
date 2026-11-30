-- Prove2me | Theorems.hex_9f.hex_38.Thm_APSCounting893_Main_nilpotent_implicit_finite_coefficient_formula
-- name    : APSCounting893.Main.nilpotent_implicit_finite_coefficient_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:51:06.801331+00:00
-- url     : https://prove2.me/theorems/9f38f81c-1a44-5dcc-aa52-9699c0208395
-- title:
--   Finite coefficient formula for a nilpotent implicit system
-- statement:
--   Let $R$ be a commutative $\mathbb Q$-algebra, let $s\in R$ satisfy $s^N=0$ for some $N\in\mathbb N$, and let
--   $$H_i(X)=X_i+sP_i(X),\qquad P_i\in R[X_1,\ldots,X_n].$$
--   Suppose $\rho\in R^n$ is an actual common root of these equations. With the actual Jacobian determinant
--   $$\Delta(X)=\det\left(\frac{\partial H_i}{\partial X_j}\right)_{i,j},$$
--   every polynomial $q\in R[X_1,\ldots,X_n]$ satisfies the finite identity
--   $$q(\rho)=\sum_{b\in\{0,\ldots,N-1\}^{n}}(-s)^{|b|}[X^b]\left(q(X)\Delta(X)\prod_{i=1}^nP_i(X)^{b_i}\right),\qquad |b|=\sum_i b_i.$$
--   There are no degree bounds on the polynomials. The statement includes $n=0$ and $N=0$; the latter hypothesis forces the coefficient ring to be the zero ring.
--
--   This formula computes the actual implicit root using finite polynomial coefficient extraction over nilpotent parameter rings. Passing to successive truncations supplies the formal-series inversion formula used in the resultant coefficient construction.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.8 and Lemma 5.9, printed p. 36 (PDF p. 38), https://arxiv.org/pdf/2602.17904. Finite nilpotent-parameter coefficient-extraction version of the explicit implicit-root identity, obtained by finite geometric expansion of the residue formula. Residue justification follows Guoce Xin, arXiv:math/0409190, Theorem 3.7 p. 10 and Lemmas 3.10–3.14 pp. 10–12, https://arxiv.org/pdf/math/0409190. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Cast.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.nilpotent_implicit_finite_coefficient_formula {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (s : R) (N : ℕ) (hN : s^N=0) (P : Fin n → MvPolynomial (Fin n) R)
    (rho : Fin n → R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C s*P i)=0)
    (q : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval rho q=
      ∑ b : Fin n → Fin N,(-s)^(∑ j : Fin n,(b j).val)*
        (q*(Matrix.of (fun i j : Fin n=>
          MvPolynomial.pderiv j (MvPolynomial.X i+MvPolynomial.C s*P i))).det*
          ∏ j : Fin n,P j^(b j).val).coeff
            (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
              (by intro j hj;exact Finset.mem_univ j)) := by sorry
