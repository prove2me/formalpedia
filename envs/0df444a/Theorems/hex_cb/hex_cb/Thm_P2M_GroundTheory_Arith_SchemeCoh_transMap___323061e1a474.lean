-- Prove2me | Theorems.hex_cb.hex_cb.Thm_P2M_GroundTheory_Arith_SchemeCoh_transMap___323061e1a474
-- name    : P2M_GroundTheory_Arith_SchemeCoh_transMap___323061e1a474
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:03:03.43865+00:00
-- url     : https://prove2.me/theorems/cbcbb74b-39aa-562b-9e0d-d76e926236c7
-- title:
--   P2 M Ground Theory Arith Scheme Coh trans Map   323061e1a474: P2 M Ground Theory Arith Scheme Coh trans Map   323061e1a474
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh trans Map   323061e1a474 construction uses the P2 M Ground Theory Arith Scheme Coh trans Map   323061e1a474 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalVanish.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalVanish.lean#L22-L26

import Mathlib
import Definitions.hex_2e.hex_ca.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalBounds
import Definitions.hex_12.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalVanish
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver reesCechModule
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (F : X.Modules)

theorem P2M_GroundTheory_Arith_SchemeCoh_transMap___323061e1a474 (n : ℕ) : ∀ c, transMap I F n c ≫ idealPowι I F (n + 1) = idealPowι I F (n + c + 1)
  := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«transMap_ι» := P2M_GroundTheory_Arith_SchemeCoh_transMap___323061e1a474
