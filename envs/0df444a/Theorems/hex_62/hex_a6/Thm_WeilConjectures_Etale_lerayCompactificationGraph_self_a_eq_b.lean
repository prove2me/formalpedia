-- Prove2me | Theorems.hex_62.hex_a6.Thm_WeilConjectures_Etale_lerayCompactificationGraph_self_a_eq_b
-- name    : WeilConjectures.Etale.lerayCompactificationGraph_self_a_eq_b
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:06:28.247444+00:00
-- url     : https://prove2.me/theorems/62a68382-3495-530d-9c44-d8ed77ffbbd6
-- title:
--   The compactification graph of a model with itself has equal projections
-- statement:
--   Let $K$ be a field, $j:X\to P$ an open immersion, $p:P\to S$ proper and locally projective over $K$ (and of finite type over $K$), $X$ Noetherian. For the closure of the graph of $X\to P\times_SP$ built from the model $(j,p)$ twice (`lerayCompactificationGraph w j p j p (𝟙 X)`), the two projections $a,b$ to $P$ are equal.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.7.10 (tag 01RH), p. 13; Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.21.5 (tag 01KM), p. 40. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayCompactificationGraph)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayCompactificationGraph_self_a_eq_b {K : Type} [Field K] {X P S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    [LocallyOfFiniteType (p ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (h : j ≫ p = (𝟙 X ≫ j) ≫ p) :
    (lerayCompactificationGraph w j p j p (𝟙 X) hp hp h).a =
      (lerayCompactificationGraph w j p j p (𝟙 X) hp hp h).b := by sorry
