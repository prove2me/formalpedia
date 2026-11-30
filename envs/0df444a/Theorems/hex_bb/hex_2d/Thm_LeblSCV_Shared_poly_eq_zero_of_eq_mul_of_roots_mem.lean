-- Prove2me | Theorems.hex_bb.hex_2d.Thm_LeblSCV_Shared_poly_eq_zero_of_eq_mul_of_roots_mem
-- name    : LeblSCV.Shared.poly_eq_zero_of_eq_mul_of_roots_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:06:42.503842+00:00
-- url     : https://prove2.me/theorems/bb2d9cd8-8638-4960-af72-c993d880b06c
-- title:
--   A lower-degree polynomial that is a continuous multiple of a monic polynomial with all roots in a disc is zero
-- statement:
--   Let $\Delta=\{w\in\mathbb C : |w-a|<\rho\}$. Let $P\in\mathbb C[X]$ be a monic polynomial all of whose roots lie in $\Delta$, let $R\in\mathbb C[X]$ with $\deg R<\deg P$, and let $Q$ be continuous on $\Delta$. If
--   $$R(w)=Q(w)\,P(w)\qquad\text{for all } w\in\Delta,$$
--   then $R=0$.
--
--   This is the one-variable core of the uniqueness statements in the Weierstrass division and preparation theorems: for fixed $z'$, a remainder of degree less than $k$ that is divisible, on the disc $\Delta$, by a Weierstrass polynomial of degree $k$ whose zeros all lie in $\Delta$, must vanish.
--
--   **Formalization Note.** Here $\deg 0=-\infty$, so $R=0$ is allowed in the hypothesis; $Q$ need only be continuous on $\Delta$.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/scv.pdf, Chapter 6, Exercise 6.2.10 (uniqueness part of Theorem 6.2.5, Weierstrass division theorem), p. 176, and the uniqueness part of Theorem 6.2.3, p. 170.

import Mathlib

namespace LeblSCV.Shared

theorem poly_eq_zero_of_eq_mul_of_roots_mem (P R : Polynomial ℂ) (Q : ℂ → ℂ) (a : ℂ) (ρ : ℝ)
    (hP : P.Monic) (hroots : ∀ α : ℂ, P.IsRoot α → α ∈ Metric.ball a ρ)
    (hR : R.degree < P.degree) (hQ : ContinuousOn Q (Metric.ball a ρ))
    (heq : ∀ w ∈ Metric.ball a ρ, R.eval w = Q w * P.eval w) : R = 0 := by sorry

end LeblSCV.Shared
