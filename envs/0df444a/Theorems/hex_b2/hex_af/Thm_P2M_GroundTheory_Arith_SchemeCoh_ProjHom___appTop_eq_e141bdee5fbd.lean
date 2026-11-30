-- Prove2me | Theorems.hex_b2.hex_af.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjHom___appTop_eq_e141bdee5fbd
-- name    : P2M_GroundTheory_Arith_SchemeCoh_ProjHom___appTop_eq_e141bdee5fbd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:34:16.067104+00:00
-- url     : https://prove2.me/theorems/b2aff528-f76f-4c9c-a3bd-35d85ccfdf3b
-- title:
--   P2 M Ground Theory Arith Scheme Coh Proj Hom   app Top eq e141bdee5fbd: P2 M Ground Theory Arith Scheme Coh Proj Hom   app Top eq e141bdee5fbd
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh Proj Hom   app Top eq e141bdee5fbd construction uses the P2 M Ground Theory Arith Scheme Coh Proj Hom   app Top eq e141bdee5fbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjSpaceHom.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjSpaceHom.lean#L31-L35

import Mathlib
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjHom
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

theorem P2M_GroundTheory_Arith_SchemeCoh_ProjHom___appTop_eq_e141bdee5fbd (V : X.Opens) (z : Γ(X, ⊤)) :
    V.ι.appTop z = V.topIso.inv (X.presheaf.map (homOfLE le_top).op z) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«ProjHom».«ι_appTop_eq» := P2M_GroundTheory_Arith_SchemeCoh_ProjHom___appTop_eq_e141bdee5fbd
