-- Prove2me | Theorems.hex_5f.hex_f5.Thm_Polynomial_truncation_henselianLocalRing
-- name    : Polynomial.truncation_henselianLocalRing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:24.072861+00:00
-- url     : https://prove2.me/theorems/5ff5782c-5b4f-5e9b-a11f-40e5ca265d2c
-- title:
--   $R[t]/(t^{n+1})$ is henselian local
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. If $R$ is henselian local, so is $R[t]/(t^{n+1})$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.4 (tag 04GH), p. 414. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_57.hex_b7.Def_Polynomial_PolynomialLocalTruncation

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.truncation_henselianLocalRing
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    HenselianLocalRing (truncationRing R n) := by sorry
