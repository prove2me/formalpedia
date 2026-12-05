-- Prove2me | Theorems.hex_cf.hex_34.Thm_WeilConjectures_CurveTrace_Nonreduced_flat_of_isField_stalk
-- name    : WeilConjectures.CurveTrace.Nonreduced.flat_of_isField_stalk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:04.769911+00:00
-- url     : https://prove2.me/theorems/cf3438ee-1331-5415-9447-b69f5bc2946e
-- title:
--   A morphism landing in points with field local rings is flat
-- statement:
--   Let $f:S\to Y$ be a morphism of schemes such that for every $s\in S$ the local ring $\mathcal O_{Y,f(s)}$ is a field. Then $f$ is flat.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Definition 29.26.1 (tag 01U3), p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
universe u

theorem WeilConjectures.CurveTrace.Nonreduced.flat_of_isField_stalk {S Y : Scheme.{u}} (f : S ⟶ Y)
    (h : ∀ s : S, IsField (Y.presheaf.stalk (f s))) : Flat f := by sorry
