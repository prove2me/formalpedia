-- Prove2me | Theorems.hex_96.hex_55.Thm_APSCounting893_Main_initial_system_finite_homotopy_lifts
-- name    : APSCounting893.Main.initial_system_finite_homotopy_lifts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:21:49.408287+00:00
-- url     : https://prove2.me/theorems/965558a9-447e-4105-9d7d-33c7bc3f36d6
-- title:
--   Actual homotopy lifts of the explicit initial-system roots
-- statement:
--   Let $A_0,\ldots,A_{n-1}$ be pairwise disjoint finite subsets of $\mathbb Q$, and let $F:\mathbb Q^n\to\mathbb Q^n$ be any polynomial system. Define
--   $$G_i(x)=\prod_{k\in A_i}\left(k^n+\sum_{j=0}^{n-1}x_jk^j\right),\qquad H(t,x)=(1-t)G(x)+tF(x).$$
--   For each choice $c_i\in A_i$, let $r_c$ be the coefficient vector of the monic polynomial $\prod_i(Z-c_i)$ below its leading coefficient. There is a finite set $P\subset\mathbb Q[[t]]^n$ such that
--   $$|P|=\prod_i|A_i|,$$
--   and
--   $$\rho\in P\iff H(t,\rho)=0\ \text{and}\ \rho(0)=r_c
--   \ \text{for some }c\in\prod_iA_i.$$
--   This constructs the actual formal-series root collection of the source's explicit initial system. Its cardinality and its constant-term parametrization supply the root factors in the homotopy product.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.1 and Lemma 5.2, printed p. 33 (PDF p. 35), and Lemma 5.7, printed pp. 35–36 (PDF pp. 37–38), https://arxiv.org/pdf/2602.17904. The arbitrary disjoint rational sets give the same explicit initial-system construction; the source uses consecutive disjoint integer intervals. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.RingTheory.PowerSeries.Basic
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_system_finite_homotopy_lifts {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (F : Fin n → MvPolynomial (Fin n) ℚ) :
    ∃ P : Finset (Fin n → PowerSeries ℚ),
      P.card=(∏ i : Fin n,(A i).card) ∧
      ∀ rho : Fin n → PowerSeries ℚ,
        rho∈P ↔
          (∀ i,MvPolynomial.aeval rho
            ((1-MvPolynomial.C Polynomial.X)*
              MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
          ∃ r : Fin n → ℚ,(∀ i,r i∈A i) ∧
            ∀ j,PowerSeries.constantCoeff (rho j)=initialRootCoordinates r j := by sorry
