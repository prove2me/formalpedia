-- Prove2me | Theorems.hex_c1.hex_ee.Thm_WeilConjectures_Etale_RST310_affineLine_fibre_dim_le_one
-- name    : WeilConjectures.Etale.RST310.affineLine_fibre_dim_le_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:03:52.47+00:00
-- url     : https://prove2.me/theorems/c1ee54e9-2a9c-5ac3-bc1a-c3e5d67adde0
-- title:
--   Fibres of $\mathbb A^1_A\to\operatorname{Spec}A$ have dimension at most one
-- statement:
--   For a commutative ring $A$ and $s\in\operatorname{Spec}A$, the fibre of $\mathbb A^1_A\to\mathbb P^1_A\to\operatorname{Spec}A$ over $s$ has topological Krull dimension at most $1$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace commutes with base change”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine

theorem WeilConjectures.Etale.RST310.affineLine_fibre_dim_le_one (A : Type) [CommRing A] (s : Spec (.of A)) :
    topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) := by sorry
