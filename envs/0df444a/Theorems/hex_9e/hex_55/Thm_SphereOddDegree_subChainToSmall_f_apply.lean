-- Prove2me | Theorems.hex_9e.hex_55.Thm_SphereOddDegree_subChainToSmall_f_apply
-- name    : SphereOddDegree.subChainToSmall_f_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:46:15.114994+00:00
-- url     : https://prove2.me/theorems/9e5506a4-6501-533f-8cd5-3ff5a243d94d
-- title:
--   Sphere Odd Degree: sub Chain To Small f apply
-- statement:
--   The Sphere Odd Degree construction uses the sub Chain To Small f apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SubordinateChains.lean#L222-L226
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SubordinateChains.lean#L222-L226

import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Mathlib
import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.subChainToSmall_f_apply
    {𝒰 : OpenCoverData X} {S : Set X} (hS : S ∈ 𝒰.sets) (n : ℕ)
    (c : subChainSubmodule R X S n) :
    (((subChainToSmall 𝒰 S hS).f n).hom c).val = (c : singularChainGroup R X n) := by sorry

attribute [defeq] SphereOddDegree.subChainToSmall_f_apply
