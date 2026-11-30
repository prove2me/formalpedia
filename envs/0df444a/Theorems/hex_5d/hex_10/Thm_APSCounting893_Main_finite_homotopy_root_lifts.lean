-- Prove2me | Theorems.hex_5d.hex_10.Thm_APSCounting893_Main_finite_homotopy_root_lifts
-- name    : APSCounting893.Main.finite_homotopy_root_lifts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:15:23.495871+00:00
-- url     : https://prove2.me/theorems/5d10bb7b-2659-462a-878c-a9f0fab2731a
-- title:
--   Finite collection of actual simple homotopy-root lifts
-- statement:
--   Let $R$ be a commutative ring and let $G,F:R^n\to R^n$ be polynomial systems. Let $S\subset R^n$ be finite, and suppose every $r\in S$ is a common zero of $G$ at which the actual Jacobian determinant of $G$ is a unit. Consider the actual homotopy
--   $$H(t,X)=(1-t)G(X)+tF(X).$$
--   There is a finite set $P\subset R[[t]]^n$ with
--   $$|P|=|S|,\qquad
--   \rho\in P\iff H(t,\rho(t))=0\ \text{and}\ \rho(0)\in S.$$
--   In particular, each selected initial root has its unique formal-series lift and distinct initial roots give distinct lifts.
--
--   This supplies the finite collection of formal roots used in the source's homotopy product. The statement describes lifts with constant term in the given set $S$; it does not assume or assert a separate global root-count bound in arbitrary extension rings.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.7 and its Hensel-lifting assertion, printed pp. 35–36 (PDF pp. 37–38), with the initial-root collection from Lemma 5.2, printed p. 33, https://arxiv.org/pdf/2602.17904. The explicit constant-term characterization isolates the lifting and cardinality part needed for the product in Lemma 5.6. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false

theorem APSCounting893.Main.finite_homotopy_root_lifts {R : Type} [CommRing R] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) R) (s : Finset (Fin n → R))
    (hRoots : ∀ r ∈ s,∀ i,MvPolynomial.eval r (G i)=0)
    (hJac : ∀ r ∈ s,IsUnit (Matrix.of
      (fun i j : Fin n=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det) :
    ∃ P : Finset (Fin n → PowerSeries R),
      P.card=s.card ∧
      ∀ rho,rho ∈ P ↔
        (∀ i,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
        (fun i=>PowerSeries.constantCoeff (rho i)) ∈ s := by sorry
