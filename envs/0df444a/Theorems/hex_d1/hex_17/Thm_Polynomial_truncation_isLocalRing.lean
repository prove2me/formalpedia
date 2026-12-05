-- Prove2me | Theorems.hex_d1.hex_17.Thm_Polynomial_truncation_isLocalRing
-- name    : Polynomial.truncation_isLocalRing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:37.312137+00:00
-- url     : https://prove2.me/theorems/d117d9ee-7e50-5436-972d-69a98172839b
-- title:
--   $R[t]/(t^{n+1})$ is local
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. If $R$ is local, so is $R[t]/(t^{n+1})$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 32.4 (tag 0AMG), p. 65. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_57.hex_b7.Def_Polynomial_PolynomialLocalTruncation

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.truncation_isLocalRing (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :
    IsLocalRing (truncationRing R n) := by sorry
