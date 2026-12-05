-- Prove2me | Theorems.hex_4f.hex_e0.Thm_WeilConjectures_Etale_lerayCompactificationGraph_baseChange
-- name    : WeilConjectures.Etale.lerayCompactificationGraph_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:06:29.366174+00:00
-- url     : https://prove2.me/theorems/4fe0d63a-1e24-540f-9940-f418b3c2582b
-- title:
--   The compactification graph of two models is functorial under base change
-- statement:
--   For cartesian base change squares of models $(j,p)$, $(k,q)$ and of $f$, the graph compactifications $T$ and $T'$ built from the scheme-theoretic image of $X$ in $P\times_SQ$ (`lerayCompactificationGraph`) are related by a map $v_T:T'\to T$ compatible with the projections and with a cartesian square on the open parts.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.6.3 (tag 01R8), p. 10; Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.18.2 (tag 01JY), p. 34; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.2.6, p. 193. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayCompactificationGraph)
variable {K : Type} [Field K] {X Y P Q S X' Y' P' Q' S' : Scheme.{0}}
  (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
  (k : Y ⟶ Q) (q : Q ⟶ S) [IsProper q]
  [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X]
  (f : X ⟶ Y) (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = (f ≫ k) ≫ q)
  (w' : S' ⟶ Spec (.of K)) (j' : X' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S') [IsProper p']
  (k' : Y' ⟶ Q') (q' : Q' ⟶ S') [IsProper q']
  [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')] [TopologicalSpace.NoetherianSpace X']
  (f' : X' ⟶ Y') (hp' : LocallyProjective K p') (hq' : LocallyProjective K q')
  (h' : j' ≫ p' = (f' ≫ k') ≫ q')
  {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {v : S' ⟶ S}
  (hj : IsPullback vX j' j vP) (hk : vX ≫ (f ≫ k) = (f' ≫ k') ≫ vQ) (wP : vP ≫ p = p' ≫ v) (wQ : vQ ≫ q = q' ≫ v)
include hj hk wP wQ

theorem WeilConjectures.Etale.lerayCompactificationGraph_baseChange :
    ∃ vT : (lerayCompactificationGraph w' j' p' k' q' f' hp' hq' h').T ⟶
        (lerayCompactificationGraph w j p k q f hp hq h).T,
      vT ≫ (lerayCompactificationGraph w j p k q f hp hq h).a =
          (lerayCompactificationGraph w' j' p' k' q' f' hp' hq' h').a ≫ vP ∧
        vT ≫ (lerayCompactificationGraph w j p k q f hp hq h).b =
          (lerayCompactificationGraph w' j' p' k' q' f' hp' hq' h').b ≫ vQ ∧
        IsPullback vX (lerayCompactificationGraph w' j' p' k' q' f' hp' hq' h').u
          (lerayCompactificationGraph w j p k q f hp hq h).u vT := by sorry
