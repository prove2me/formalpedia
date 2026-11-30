-- Prove2me | Theorems.hex_5c.hex_25.Thm_APSCounting893_Main_formal_root_at_constant_point
-- name    : APSCounting893.Main.formal_root_at_constant_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:05:25.264953+00:00
-- url     : https://prove2.me/theorems/5c253a42-1d57-4b03-b7a0-992568d39810
-- title:
--   Unique formal-series lifting at a simple constant root
-- statement:
--   Let $R$ be a commutative ring and let $H_1,\ldots,H_n\in R[t][X_1,\ldots,X_n]$. Suppose $r\in R^n$ satisfies $H(0,r)=0$ and the determinant of the actual Jacobian matrix $\partial H/\partial X$ at $(0,r)$ is a unit in $R$. Then there is a unique tuple of formal power series
--   $$\rho(t)\in R[[t]]^n,\qquad \rho(0)=r,\qquad H(t,\rho(t))=0.$$
--   The zero-variable case is included.
--
--   This is the simple-root lifting step used in the source's homotopy construction. Taking $R$ to be the polynomial ring in the input coefficients retains polynomial dependence of every lifted coefficient on those inputs.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.7 and its multivariate Hensel-lifting proof, printed pp. 35–36 (PDF pp. 37–38), https://arxiv.org/pdf/2602.17904, citing Eisenbud, Commutative Algebra, Exercise 7.26. This states and proves the individual simple-root lift with its prescribed constant term; the separate global root-count assertion of Lemma 5.7 is not assumed. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false

theorem APSCounting893.Main.formal_root_at_constant_point {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) (Polynomial R)) (r : Fin n → R)
    (hZero : ∀ i,MvPolynomial.eval₂ (Polynomial.evalRingHom 0) r (H i)=0)
    (hJac : IsUnit (MvPolynomial.eval₂ (Polynomial.evalRingHom 0) r
      (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j (H i))).det)) :
    ∃! rho : Fin n → PowerSeries R,
      (∀ i,PowerSeries.constantCoeff (rho i)=r i) ∧
      ∀ i,MvPolynomial.aeval rho (H i)=0 := by sorry
