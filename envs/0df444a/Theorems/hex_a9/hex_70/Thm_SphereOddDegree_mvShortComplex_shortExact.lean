-- Prove2me | Theorems.hex_a9.hex_70.Thm_SphereOddDegree_mvShortComplex_shortExact
-- name    : SphereOddDegree.mvShortComplex_shortExact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:48:44.680076+00:00
-- url     : https://prove2.me/theorems/a9705acc-b1b7-526f-bc81-0091c2aa5bfe
-- title:
--   Sphere Odd Degree: mv Short Complex short Exact
-- statement:
--   The Sphere Odd Degree construction uses the mv Short Complex short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietorisSES.lean#L337-L340
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietorisSES.lean#L337-L340

import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
import Definitions.hex_ea.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsQuasiIso
import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits TopologicalSpace
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem SphereOddDegree.mvShortComplex_shortExact (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    (mvShortComplex R U V hUV).ShortExact := by sorry
