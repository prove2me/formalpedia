-- Prove2me | Theorems.hex_9a.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_complexPoints_self_a88eb6bfb262
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_complexPoints_self_a88eb6bfb262
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:46.659885+00:00
-- url     : https://prove2.me/theorems/9a1e1049-2a22-50a2-a86c-d366cc380052
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme complex Points self a88eb6bfb262: P2 M Ground Theory Heights  Heights Proj Scheme complex Points self a88eb6bfb262
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme complex Points self a88eb6bfb262 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme complex Points self a88eb6bfb262 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPoints.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPoints.lean#L109-L112

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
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
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
attribute [instance] ProjScheme.isClosedImmersion
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
variable (X : ProjScheme A N)

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_complexPoints_self_a88eb6bfb262 (ρ : A →+* ℂ) : (self A N).complexPoints ρ = Set.univ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«complexPoints_self» := P2M_GroundTheory_Heights__Heights_ProjScheme_complexPoints_self_a88eb6bfb262
