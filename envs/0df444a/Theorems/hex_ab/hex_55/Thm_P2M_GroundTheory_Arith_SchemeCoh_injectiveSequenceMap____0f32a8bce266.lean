-- Prove2me | Theorems.hex_ab.hex_55.Thm_P2M_GroundTheory_Arith_SchemeCoh_injectiveSequenceMap____0f32a8bce266
-- name    : P2M_GroundTheory_Arith_SchemeCoh_injectiveSequenceMap____0f32a8bce266
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:20:56.976568+00:00
-- url     : https://prove2.me/theorems/ab55270d-9622-562b-bc47-f5117da8679d
-- title:
--   P2 M Ground Theory Arith Scheme Coh injective Sequence Map    0f32a8bce266: P2 M Ground Theory Arith Scheme Coh injective Sequence Map    0f32a8bce266
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh injective Sequence Map    0f32a8bce266 construction uses the P2 M Ground Theory Arith Scheme Coh injective Sequence Map    0f32a8bce266 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/NaturalLeray.lean#L135-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/NaturalLeray.lean#L135-L135

import Mathlib
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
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
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}}
variable {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}

theorem P2M_GroundTheory_Arith_SchemeCoh_injectiveSequenceMap____0f32a8bce266 (φ : F ⟶ G) : (injectiveSequenceMap φ).τ₁ = φ := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«injectiveSequenceMap_τ₁» := P2M_GroundTheory_Arith_SchemeCoh_injectiveSequenceMap____0f32a8bce266
