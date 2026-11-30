-- Prove2me | Theorems.hex_59.hex_d2.Thm_P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__c97ce8e4212a
-- name    : P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__c97ce8e4212a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:31:37.583226+00:00
-- url     : https://prove2.me/theorems/59d212b3-975b-56f0-9239-3159ef5f2d6d
-- title:
--   P2 M Ground Theory Arith Scheme Coh Finite H of short Exact  c97ce8e4212a: P2 M Ground Theory Arith Scheme Coh Finite H of short Exact  c97ce8e4212a
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh Finite H of short Exact  c97ce8e4212a construction uses the P2 M Ground Theory Arith Scheme Coh Finite H of short Exact  c97ce8e4212a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CohFinite.lean#L45-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CohFinite.lean#L45-L61

import Mathlib
import Definitions.hex_b3.hex_fe.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ExistsGeneratingSectionsTwist
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits Abelian
universe w' u
noncomputable section
variable {X : Scheme.{u}} [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
variable {A}
variable [IsNoetherianRing A]

theorem P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__c97ce8e4212a {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : FiniteH.{w'} A S.X₂) (h₃ : FiniteH.{w'} A S.X₃) : FiniteH.{w'} A S.X₁ := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«FiniteH».«of_shortExact₁» := P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__c97ce8e4212a
