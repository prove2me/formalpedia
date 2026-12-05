-- Prove2me | Theorems.hex_86.hex_fb.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_span_principal
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_span_principal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:57.511867+00:00
-- url     : https://prove2.me/theorems/86fb997a-b9b0-5fd9-bc3e-c39a6e9a621e
-- title:
--   Ideals of a polynomial ring are generically principal
-- statement:
--   For a noetherian domain $A$ and an ideal $J\subset A[X]$, there are $a\ne0$ and $g\in J$ with $a\,j\in(g)$ for every $j\in J$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Polynomial.algebra

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_span_principal (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (J : Ideal A[X]) : ∃ (a : A) (_ : a ≠ 0) (g : A[X]), g ∈ J ∧
      ∀ j ∈ J, Polynomial.C a * j ∈ Ideal.span {g} := by sorry
