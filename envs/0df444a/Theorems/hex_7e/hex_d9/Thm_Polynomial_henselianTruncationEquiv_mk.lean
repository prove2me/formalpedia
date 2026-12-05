-- Prove2me | Theorems.hex_7e.hex_d9.Thm_Polynomial_henselianTruncationEquiv_mk
-- name    : Polynomial.henselianTruncationEquiv_mk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:55:12.106917+00:00
-- url     : https://prove2.me/theorems/7ed9be18-28d9-53c6-957c-6ba41f8ff86a
-- title:
--   `henselianTruncationEquiv` on polynomials
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $R$ henselian local and $p\in R[t]$, `henselianTruncationEquiv R n` sends the class of $p$ in $R\langle t\rangle/(t^{n+1})$ to its class in $R[t]/(t^{n+1})$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9a.hex_ee.Def_Polynomial_HenselianTruncationComparisonHeavy
import Mathlib

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianTruncationEquiv_mk
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) (p : R[X]) :
    henselianTruncationEquiv R n
      (Ideal.Quotient.mk (henselianTruncationIdeal R n)
        (algebraMap R[X] (henselianOrigin R) p)) =
      Ideal.Quotient.mk (truncationIdeal R n) p := by sorry
