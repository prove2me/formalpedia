-- Prove2me | Theorems.hex_6f.hex_b7.Thm_Polynomial_henselianTruncationPolynomialMap_surjective
-- name    : Polynomial.henselianTruncationPolynomialMap_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:30.685067+00:00
-- url     : https://prove2.me/theorems/6fb7b3de-7b18-5e45-9110-4d49a431e37f
-- title:
--   $R[t]\to R\langle t\rangle/(t^{n+1})$ is surjective
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $R$ henselian local, the map $R[t]\to R\langle t\rangle/(t^{n+1})$ is surjective.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianTruncationPolynomialMap_surjective
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    Function.Surjective (fun p : R[X] ↦
      Ideal.Quotient.mk (henselianTruncationIdeal R n)
        (algebraMap R[X] (henselianOrigin R) p)) := by sorry
