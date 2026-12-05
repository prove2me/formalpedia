-- Prove2me | Theorems.hex_a4.hex_2e.Thm_WeilConjectures_PoincareDuality_TraceFK_CoefficientComponent_counit_chain
-- name    : WeilConjectures.PoincareDuality.TraceFK.CoefficientComponent.counit_chain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:35.669146+00:00
-- url     : https://prove2.me/theorems/a42e890d-0900-546f-8bdb-43b422ab865e
-- title:
--   Rewriting a chain of composites under a functor
-- statement:
--   For a functor $J:\mathcal C\to\mathcal D$ and morphisms with $\chi=c_0\,c_1\,J(pqv)$, $pq=t$, $c_1J(t)\,J(v)\,\varepsilon=u$ and $c_0u=\gamma$, one has $\chi\,\varepsilon=\gamma$. A bookkeeping lemma for composites, with no further content.
-- source:
--   Auxiliary lemma of this formalization (category theory, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 400000
open CategoryTheory
universe uA uB uC uD vA vB vC vD

theorem WeilConjectures.PoincareDuality.TraceFK.CoefficientComponent.counit_chain {C : Type uC} {D : Type uD}
    [Category.{vC} C] [Category.{vD} D] (J : C ⥤ D)
    {X Y Z W : C} {S T V : D}
    (c₀ : S ⟶ T) (c₁ : T ⟶ J.obj X)
    (p : X ⟶ Y) (q : Y ⟶ Z) (v : Z ⟶ W) (ε : J.obj W ⟶ V)
    (t : X ⟶ Z) (u : T ⟶ V) (χ : S ⟶ J.obj W) (γ : S ⟶ V)
    (hχ : χ = c₀ ≫ c₁ ≫ J.map (p ≫ q ≫ v))
    (hp : p ≫ q = t)
    (hc : (c₁ ≫ J.map t) ≫ (J.map v ≫ ε) = u)
    (ht : c₀ ≫ u = γ) : χ ≫ ε = γ := by sorry
