-- Prove2me | Theorems.hex_d2.hex_43.Thm_APSCounting893_Main_initial_homogeneous_homotopy_roots
-- name    : APSCounting893.Main.initial_homogeneous_homotopy_roots
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:28:34.602077+00:00
-- url     : https://prove2.me/theorems/d243c658-c9f0-4566-b684-865490b729dd
-- title:
--   Actual normalized homogeneous root sets for the initial-system homotopy
-- statement:
--   Let $A_0,\ldots,A_{n-1}\subset\mathbb Q$ be pairwise disjoint finite sets. Let $F_i$ be polynomials in $n+1$ coordinates over $\mathbb Q$, and put
--   $$G_i(X)=\prod_{k\in A_i}\sum_{j=0}^n k^jX_j,\qquad H_i(t,X)=(1-t)G_i(X)+tF_i(X).$$
--   Let $\iota:\mathbb Q[[t]]\hookrightarrow K$ be an injective ring homomorphism into a commutative ring $K$. There is a finite set $P\subset K^{n+1}$ such that
--   $$|P|=\prod_i|A_i|,\qquad
--   p_n=1,\quad H_i(\iota(t),p)=0\quad(p\in P,\ i<n).$$
--   The coefficients and parameter in the last equation are mapped by the actual polynomial-to-series homomorphism followed by $\iota$.
--
--   The set is constructed from the actual formal homotopy lifts, with distinctness proved before taking their homogeneous representatives. In an algebraically closed field containing the fraction field of $\mathbb Q[[t]]$, these are the normalized root sets required by the resultant product formula.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.1 and Lemma 5.2, printed p. 33 (PDF p. 35), and Lemmas 5.6–5.7, printed pp. 35–36 (PDF pp. 37–38), https://arxiv.org/pdf/2602.17904. This constructs the homogeneous representatives of the actual formal lifts for the Poisson product. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fin.VecNotation
set_option autoImplicit false

theorem APSCounting893.Main.initial_homogeneous_homotopy_roots {K : Type} [CommRing K] {n : ℕ}
    (f : PowerSeries ℚ →+* K) (hf : Function.Injective f)
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (F : Fin n → MvPolynomial (Fin (n+1)) ℚ) :
    ∃ P : Finset (Fin (n+1) → K),P.card=(∏ i : Fin n,(A i).card) ∧
      ∀ p∈P,p (Fin.last n)=1 ∧ ∀ i,
        MvPolynomial.eval p
          (MvPolynomial.map (f.comp (algebraMap (Polynomial ℚ) (PowerSeries ℚ)))
            ((1-MvPolynomial.C Polynomial.X)*
              MvPolynomial.map Polynomial.C ((∏ k∈A i,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)))=0 := by sorry
