-- Prove2me | Theorems.hex_6a.hex_f9.Thm_APSCounting893_Main_truncated_homotopy_factor_degree
-- name    : APSCounting893.Main.truncated_homotopy_factor_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:06:31.041805+00:00
-- url     : https://prove2.me/theorems/6af94d68-8af6-58ca-ac1f-ea3224513019
-- title:
--   Degree of the actual homotopy factor after root truncation
-- statement:
--   Let $U,V$ be polynomials of total degree at most $d$ in $n$ variables over a commutative ring. For any tuple $\rho$ of formal power series and any $M\ge0$, put $\tau_i=\operatorname{trunc}_{M+1}\rho_i$. Then the actual substituted homotopy factor satisfies
--   $$\deg_t\bigl((1-t)U(\tau(t))+tV(\tau(t))\bigr)\le Md+1.$$
--
--   This explicit finite-polynomial bound controls interpolation of the factors used in the truncated homotopy resultant computation. It applies to every truncation, including zero polynomials and $M=0$.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, proof of Lemma 5.12, printed p. 40 (PDF p. 42), bounding the polynomial degree of the finite homotopy product before interpolation in t and final truncation. The displayed estimate is an explicit degree-inequality consequence for that same product; root truncations are constructed in Lemma 5.11, printed pp. 38–39 (PDF pp. 40–41). https://arxiv.org/pdf/2602.17904. Supports the coefficient construction used in STOC 2027 submission #893 Theorem 6.4.

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main
open APSCounting893.Main

theorem APSCounting893.Main.truncated_homotopy_factor_degree {R : Type} [CommRing R] {n : ℕ}
    (U V : MvPolynomial (Fin n) R) (rho : Fin n → PowerSeries R) (M d : ℕ)
    (hU : U.totalDegree ≤ d) (hV : V.totalDegree ≤ d) :
    (MvPolynomial.eval (fun i=>PowerSeries.trunc (M+1) (rho i))
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C U+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C V)).natDegree ≤ M*d+1 := by sorry
