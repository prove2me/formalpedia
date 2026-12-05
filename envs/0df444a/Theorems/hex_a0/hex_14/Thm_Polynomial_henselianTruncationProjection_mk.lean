-- Prove2me | Theorems.hex_a0.hex_14.Thm_Polynomial_henselianTruncationProjection_mk
-- name    : Polynomial.henselianTruncationProjection_mk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:18.86205+00:00
-- url     : https://prove2.me/theorems/a01465e6-d65a-58cc-a263-14bcf8e33cf1
-- title:
--   Projections of $R\langle t\rangle/(t^{n+1})$ on classes
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $m\le n$ and $z\in R\langle t\rangle$, the projection sends the class of $z$ modulo $t^{n+1}$ to its class modulo $t^{m+1}$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fa.hex_5a.Def_Polynomial_HenselianTruncationProjections

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianTruncationProjection_mk
    (R : Type u) [CommRing R] [IsLocalRing R]
    {m n : ℕ} (h : m ≤ n) (z : henselianOrigin R) :
    henselianTruncationProjection R h (Ideal.Quotient.mk (henselianTruncationIdeal R n) z) =
      Ideal.Quotient.mk (henselianTruncationIdeal R m) z := by sorry
