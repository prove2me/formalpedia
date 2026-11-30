-- Prove2me | Theorems.hex_ae.hex_15.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_complexPoints_base_899a2f1cbbf7
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_complexPoints_base_899a2f1cbbf7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:45.717133+00:00
-- url     : https://prove2.me/theorems/ae15dcc3-d328-565b-aecd-5ddbbde747a1
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme complex Points base 899a2f1cbbf7: P2 M Ground Theory Heights  Heights Proj Scheme complex Points base 899a2f1cbbf7
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme complex Points base 899a2f1cbbf7 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme complex Points base 899a2f1cbbf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPointsBase.lean#L91-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPointsBase.lean#L91-L133

import Mathlib
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization NumberField
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable (A : Type u) [CommRing A] (N : ℕ)
variable {A N}

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_complexPoints_base_899a2f1cbbf7 (ρ : A →+* ℂ) :
    (base A N).complexPoints ρ =
      {Projectivization.mk ℂ (Pi.single 0 1) (by simp [funext_iff, Pi.single_apply])} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«complexPoints_base» := P2M_GroundTheory_Heights__Heights_ProjScheme_complexPoints_base_899a2f1cbbf7
