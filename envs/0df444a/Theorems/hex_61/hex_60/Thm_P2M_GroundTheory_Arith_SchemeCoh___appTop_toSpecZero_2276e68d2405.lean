-- Prove2me | Theorems.hex_61.hex_60.Thm_P2M_GroundTheory_Arith_SchemeCoh___appTop_toSpecZero_2276e68d2405
-- name    : P2M_GroundTheory_Arith_SchemeCoh___appTop_toSpecZero_2276e68d2405
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:08.606379+00:00
-- url     : https://prove2.me/theorems/6160c953-905a-5f37-bf13-5e850f10a809
-- title:
--   P2 M Ground Theory Arith Scheme Coh   app Top to Spec Zero 2276e68d2405: P2 M Ground Theory Arith Scheme Coh   app Top to Spec Zero 2276e68d2405
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh   app Top to Spec Zero 2276e68d2405 construction uses the P2 M Ground Theory Arith Scheme Coh   app Top to Spec Zero 2276e68d2405 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/PSpaceFinite.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/PSpaceFinite.lean#L24-L40

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem P2M_GroundTheory_Arith_SchemeCoh___appTop_toSpecZero_2276e68d2405 (z : 𝒜 0) :
    (Proj.basicOpen 𝒜 1).ι.appTop ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso _).inv z)) =
      (Proj.basicOpen 𝒜 1).topIso.inv
        (Proj.awayToSection 𝒜 1 (HomogeneousLocalization.fromZeroRingHom 𝒜 _ z)) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«ι_appTop_toSpecZero» := P2M_GroundTheory_Arith_SchemeCoh___appTop_toSpecZero_2276e68d2405
