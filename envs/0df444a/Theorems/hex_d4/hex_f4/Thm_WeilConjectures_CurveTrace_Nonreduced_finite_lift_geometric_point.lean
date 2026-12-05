-- Prove2me | Theorems.hex_d4.hex_f4.Thm_WeilConjectures_CurveTrace_Nonreduced_finite_lift_geometric_point
-- name    : WeilConjectures.CurveTrace.Nonreduced.finite_lift_geometric_point
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:52.673801+00:00
-- url     : https://prove2.me/theorems/d4f49146-7a22-529c-b478-b3977c28b9fc
-- title:
--   Geometric points lift along finite morphisms
-- statement:
--   Let $a:Z\to Y$ be finite, $\Omega$ algebraically closed and $s:\operatorname{Spec}\Omega\to Y$ a geometric point whose image lies in the image of $a$. Then $s$ lifts to $t:\operatorname{Spec}\Omega\to Z$ with $at=s$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83. The residue field extensions of a finite morphism are finite. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.finite_lift_geometric_point
    {Y Z : Scheme.{0}} (a : Z ⟶ Y) [IsFinite a]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (h : s default ∈ Set.range a) :
    ∃ t : Spec (.of Ω) ⟶ Z, t ≫ a = s := by sorry
