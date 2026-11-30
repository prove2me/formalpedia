-- Prove2me | Theorems.hex_a4.hex_9b.Thm_APSCounting893_Main_initial_tuple_homotopy_product
-- name    : APSCounting893.Main.initial_tuple_homotopy_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:52:22.95556+00:00
-- url     : https://prove2.me/theorems/a49bc24d-6c3b-5994-ba0a-5b507c249d51
-- title:
--   Indexing the actual formal-root product by selected initial tuples
-- statement:
--   Let $A_0,\ldots,A_{n-1}$ be pairwise disjoint finite rational sets. Define the actual initial equations
--   $$G_i(X)=\prod_{a\in A_i}\left(a^n+\sum_{k<n}a^kX_k\right),$$
--   and let $F$ be any rational polynomial system. For a selected tuple $c\in\prod_i A_i$, define its initial point by
--   $$r_k(c)=[T^k]\prod_{i<n}(T-c_i).$$
--   There is an injective family of actual formal roots $\rho_c\in\mathbb Q[[t]]^n$ such that
--   $$\rho_c(0)=r(c),\qquad (1-t)G(\rho_c(t))+tF(\rho_c(t))=0.$$
--   If a finite set $S$ consists of actual roots of this same homotopy, all with constant points of the form $r(c)$, and $|S|=\prod_i|A_i|$, then every polynomial-valued function $f$ satisfies
--   $$\prod_{\rho\in S}f(\rho)=\prod_{c\in\prod_iA_i}f(\rho_c).$$
--
--   This replaces the finite root set in the homotopy resultant product by explicit selected initial tuples. The roots are actual formal solutions, and equality of the products follows from uniqueness at each simple initial point.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemmas 5.2–5.4, printed pp. 33–35 (PDF pp. 35–37), and Lemmas 5.6–5.7, printed pp. 35–36 (PDF pp. 37–38), identifying actual formal homotopy roots with selected simple initial points before the resultant product is evaluated using Lemma 5.12. https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.Card
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_tuple_homotopy_product {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (F : Fin n → MvPolynomial (Fin n) ℚ) :
    ∃ lift : ((i : Fin n) → A i) → Fin n → PowerSeries ℚ,
      (∀ c,(∀ i,PowerSeries.constantCoeff (lift c i)=initialRootCoordinates (fun k=>c k) i) ∧
        ∀ i,MvPolynomial.aeval (lift c)
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
      Function.Injective lift ∧
      ∀ (S : Finset (Fin n → PowerSeries ℚ)),
        S.card=(∏ i : Fin n,(A i).card) →
        (∀ rho∈S,
          (∀ i,MvPolynomial.aeval rho
            ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))=0) ∧
          ∃ r : Fin n → ℚ,(∀ i,r i∈A i) ∧
            ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) →
        ∀ f : (Fin n → PowerSeries ℚ) → Polynomial ℚ,
          (∏ rho∈S,f rho)=∏ c : ((i : Fin n) → A i),f (lift c) := by sorry
