-- Prove2me | Theorems.hex_7f.hex_63.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_conjPoint_conjPoint_f252c8900b82
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_conjPoint_conjPoint_f252c8900b82
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:48.302268+00:00
-- url     : https://prove2.me/theorems/7f63fdfa-810b-5875-9692-4bed4c83bc51
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme conj Point conj Point f252c8900b82: P2 M Ground Theory Heights  Heights Proj Scheme conj Point conj Point f252c8900b82
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme conj Point conj Point f252c8900b82 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme conj Point conj Point f252c8900b82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPoints.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPoints.lean#L106-L107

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

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_conjPoint_conjPoint_f252c8900b82 (ρ : A →+* ℂ) (x : X.complexPoints ρ) :
    ((X.conjPoint ((starRingEnd ℂ).comp ρ) (X.conjPoint ρ x)) : CP N) = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«conjPoint_conjPoint» := P2M_GroundTheory_Heights__Heights_ProjScheme_conjPoint_conjPoint_f252c8900b82
