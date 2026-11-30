-- Prove2me | Theorems.hex_63.hex_2e.Thm_SphereOddDegree_keepHom_generator
-- name    : SphereOddDegree.keepHom_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:54:03.835717+00:00
-- url     : https://prove2.me/theorems/632e44d9-8070-54e1-9fbb-5ba8331c6eed
-- title:
--   Sphere Odd Degree: keep Hom generator
-- statement:
--   The Sphere Odd Degree construction uses the keep Hom generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CoordinateProjection.lean#L19-L34
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CoordinateProjection.lean#L19-L34

import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.keepHom_generator {n : ℕ} (P : singularSimplices X n → Prop) [DecidablePred P]
    (σ : singularSimplices X n) :
    (keepHom R X P).hom (chainGenerator R X n σ)
      = if P σ then chainGenerator R X n σ else 0 := by sorry
