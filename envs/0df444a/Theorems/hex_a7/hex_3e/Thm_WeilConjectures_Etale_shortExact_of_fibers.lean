-- Prove2me | Theorems.hex_a7.hex_3e.Thm_WeilConjectures_Etale_shortExact_of_fibers
-- name    : WeilConjectures.Etale.shortExact_of_fibers
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:29.394166+00:00
-- url     : https://prove2.me/theorems/a73e08c8-b4b5-5d26-9f49-4cb849697a0a
-- title:
--   Short exactness of étale sheaves can be tested on a conservative family of points
-- statement:
--   Let $T$ be a scheme (universe $u$) and $P$ a conservative family of points of the small étale site of $T$. A short complex $S$ of abelian sheaves on $T_{ét}$ is short exact as soon as its image under the stalk functor of every point of $P$ is short exact.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 29.10 (tag 03PU): a map of étale sheaves is injective, surjective or an isomorphism iff it is so on all stalks at geometric points; a complex is exact iff it is exact on stalks, p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
open ZeroObject

theorem WeilConjectures.Etale.shortExact_of_fibers {T : Scheme.{u}}
    {P : ObjectProperty (smallEtaleSiteTopology T).Point.{u + 1}}
    (hP : P.IsConservativeFamilyOfPoints) (S : ShortComplex (SmallEtaleAbelianSheaf T))
    (h : ∀ Φ : P.FullSubcategory, (S.map (Φ.obj.sheafFiber (A := Ab.{u + 1}))).ShortExact) :
    S.ShortExact := by sorry
