-- Prove2me | Theorems.hex_80.hex_20.Thm_Polynomial_henselianTruncation_free_finite_finrank
-- name    : Polynomial.henselianTruncation_free_finite_finrank
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:31.320492+00:00
-- url     : https://prove2.me/theorems/80205074-018a-5603-9301-3c35e1a42447
-- title:
--   $R\langle t\rangle/(t^{n+1})$ is free of rank $n+1$
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $R$ henselian local, $R\langle t\rangle/(t^{n+1})$ is a free $R$-module of rank $n+1$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 b) ($H^0(U,\mathcal O)=A\{t\}$, $H^0(V,\mathcal O)=A$, $H^0(U_\nu,\mathcal O)=A\{t\}/t^{\nu+1}A\{t\}$, a free $A$-module), p. 79 (PDF p. 95). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianTruncation_free_finite_finrank
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    Module.Free R (henselianTruncationRing R n) ∧
      Module.Finite R (henselianTruncationRing R n) ∧
        Module.finrank R (henselianTruncationRing R n) = n + 1 := by sorry
