-- Prove2me | Theorems.hex_5f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_projPoint_ext_b66146dd91c6
-- name    : P2M_GroundTheory_Heights__Heights_projPoint_ext_b66146dd91c6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:05:23.122657+00:00
-- url     : https://prove2.me/theorems/5fc7b6df-a82d-45fa-b445-0d146c611d99
-- title:
--   P2 M Ground Theory Heights  Heights proj Point ext b66146dd91c6: P2 M Ground Theory Heights  Heights proj Point ext b66146dd91c6
-- statement:
--   The P2 M Ground Theory Heights  Heights proj Point ext b66146dd91c6 construction uses the P2 M Ground Theory Heights  Heights proj Point ext b66146dd91c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L124-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L124-L130

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
variable {A : Type*} [CommRing A]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_projPoint_ext_b66146dd91c6 {x y : projectiveSpace A N}
    (h : ∀ d, ∀ f ∈ ProjSpace.grading A N d,
      f ∈ x.asHomogeneousIdeal ↔ f ∈ y.asHomogeneousIdeal) : x = y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«projPoint_ext» := P2M_GroundTheory_Heights__Heights_projPoint_ext_b66146dd91c6
