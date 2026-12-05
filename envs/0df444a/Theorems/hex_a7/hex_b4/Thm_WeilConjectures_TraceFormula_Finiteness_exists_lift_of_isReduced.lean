-- Prove2me | Theorems.hex_a7.hex_b4.Thm_WeilConjectures_TraceFormula_Finiteness_exists_lift_of_isReduced
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_lift_of_isReduced
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:01:02.99584+00:00
-- url     : https://prove2.me/theorems/a7b470b7-a925-5bf2-919d-852351e9022b
-- title:
--   Maps from reduced schemes factor through immersions
-- statement:
--   Let $j:S\to X$ be an immersion and $g:Y\to X$ with $Y$ reduced and image contained in the image of $j$. Then $g$ factors through $j$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.exists_lift_of_isReduced {S X Y : Scheme.{u}} (j : S ⟶ X) [IsImmersion j] (g : Y ⟶ X)
    [IsReduced Y] (hg : Set.range g ⊆ Set.range j) : ∃ l : Y ⟶ S, l ≫ j = g := by sorry
