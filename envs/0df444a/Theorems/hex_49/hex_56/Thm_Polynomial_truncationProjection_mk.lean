-- Prove2me | Theorems.hex_49.hex_56.Thm_Polynomial_truncationProjection_mk
-- name    : Polynomial.truncationProjection_mk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:24.282791+00:00
-- url     : https://prove2.me/theorems/4956bfff-8243-56f2-97cc-2eeb20426f88
-- title:
--   Projections of $R[t]/(t^{n+1})$ on classes
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $m\le n$ and $p\in R[t]$, the projection sends the class of $p$ modulo $t^{n+1}$ to its class modulo $t^{m+1}$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fa.hex_5a.Def_Polynomial_HenselianTruncationProjections

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.truncationProjection_mk
    (R : Type u) [CommRing R] {m n : ℕ} (h : m ≤ n) (p : R[X]) :
    truncationProjection R h (Ideal.Quotient.mk (truncationIdeal R n) p) =
      Ideal.Quotient.mk (truncationIdeal R m) p := by sorry
