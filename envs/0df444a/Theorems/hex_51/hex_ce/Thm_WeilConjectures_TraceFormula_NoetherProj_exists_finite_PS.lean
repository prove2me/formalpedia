-- Prove2me | Theorems.hex_51.hex_ce.Thm_WeilConjectures_TraceFormula_NoetherProj_exists_finite_PS
-- name    : WeilConjectures.TraceFormula.NoetherProj.exists_finite_PS
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:09:29.048152+00:00
-- url     : https://prove2.me/theorems/51cefba0-0e97-5017-ae7a-d7820c2ac37f
-- title:
--   Noether normalization over an infinite field: a finite map to projective space
-- statement:
--   Let $K$ be an infinite field, $Y$ a scheme with a finite morphism $a:Y\to\mathbb P^N_K$, and suppose the topological Krull dimension of $Y$ is at most $n$. Then there is a finite morphism $\pi:Y\to\mathbb P^n_K$ compatible with the structure maps to $\operatorname{Spec}K$.
-- source:
--   Classical Noether normalization by generic linear projections; no page-checked reference is cited for this Lean form. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

open WeilConjectures WeilConjectures.TraceFormula
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open WeilConjectures.TraceFormula.Proj
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {N : ℕ}

theorem WeilConjectures.TraceFormula.NoetherProj.exists_finite_PS [Infinite K] {n : ℕ} {Y : Scheme.{0}} (a : Y ⟶ PS K N) [IsFinite a]
    (hdim : topologicalKrullDim Y ≤ n) :
    ∃ π : Y ⟶ PS K n, IsFinite π ∧ π ≫ ProjSpace.π K n = a ≫ ProjSpace.π K N := by sorry
