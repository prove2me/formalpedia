-- Prove2me | Theorems.hex_5c.hex_5e.Thm_SphereOddDegree_keepHom_eq_self_of_mem
-- name    : SphereOddDegree.keepHom_eq_self_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:02:36.311642+00:00
-- url     : https://prove2.me/theorems/5c5e3072-eec0-580a-b4fb-dc58a6d80bb0
-- title:
--   Sphere Odd Degree: keep Hom eq self of mem
-- statement:
--   The Sphere Odd Degree construction uses the keep Hom eq self of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CoordinateProjection.lean#L59-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CoordinateProjection.lean#L59-L74

import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.keepHom_eq_self_of_mem {n : ℕ} {S : Set X}
    [DecidablePred (IsSubordinate (X := X) S (n := n))]
    {c : singularChainGroup R X n} (hc : c ∈ subChainSubmodule R X S n) :
    (keepHom R X (IsSubordinate S)).hom c = c := by sorry
