-- Prove2me | Theorems.hex_62.hex_71.Thm_APSCounting893_Main_homotopy_product_truncation
-- name    : APSCounting893.Main.homotopy_product_truncation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:23:15.133702+00:00
-- url     : https://prove2.me/theorems/62712f4d-26b3-5c6f-9d53-6714c98348bd
-- title:
--   Finite truncations preserve the actual homotopy product
-- statement:
--   Let $R$ be a commutative ring, $I$ a finite index set, and $H_i(t,x)$ polynomials over $R$ with parameter $t$. Let $\rho_i(t)$ be vectors of formal power series, let $e_i\ge0$ be integers, and let $a(t)\in R[t]$. Write $\tau_N$ for truncation to degrees strictly below $N$. Then
--   $$\tau_N\left(a(t)\prod_{i\in I}H_i(t,\rho_i(t))^{e_i}\right)
--   =\tau_N\left(a(t)\prod_{i\in I}H_i(t,\tau_N\rho_i(t))^{e_i}\right).$$
--   The polynomial on the right is embedded into the formal-series ring before the final truncation.
--
--   This is the finite approximation identity used in the source's resultant computation: truncating the root series before polynomial evaluation, powers and products preserves every retained coefficient. It requires no factorization or root equation as an additional assumption.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.12, printed pp. 39–40 (PDF pp. 41–42), especially the replacement of actual formal roots by their truncations in the Poisson product and the final truncation before evaluating at t=1, https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false

theorem APSCounting893.Main.homotopy_product_truncation {R ι σ : Type} [CommRing R]
    (N : ℕ) (s : Finset ι) (e : ι → ℕ) (a : Polynomial R)
    (H : ι → MvPolynomial σ (Polynomial R)) (rho : ι → σ → PowerSeries R) :
    PowerSeries.trunc N
      ((a : PowerSeries R)*(∏ i∈s,(MvPolynomial.aeval (rho i) (H i))^(e i)))=
    PowerSeries.trunc N
      (a*(∏ i∈s,(MvPolynomial.eval (fun j=>PowerSeries.trunc N (rho i j)) (H i))^(e i)) :
        Polynomial R) := by sorry
