-- Prove2me | Theorems.hex_4c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_mem_projPoint_c1b647c5ed52
-- name    : P2M_GroundTheory_Heights__Heights_mem_projPoint_c1b647c5ed52
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:06:40.270853+00:00
-- url     : https://prove2.me/theorems/4ce9dd90-7293-4844-8133-afd8d8cd0e51
-- title:
--   P2 M Ground Theory Heights  Heights mem proj Point c1b647c5ed52: P2 M Ground Theory Heights  Heights mem proj Point c1b647c5ed52
-- statement:
--   The P2 M Ground Theory Heights  Heights mem proj Point c1b647c5ed52 construction uses the P2 M Ground Theory Heights  Heights mem proj Point c1b647c5ed52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L150-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L150-L153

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

theorem P2M_GroundTheory_Heights__Heights_mem_projPoint_c1b647c5ed52 (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (hw : w ≠ 0)
    {f : MvPolynomial (Fin (N + 1)) A} {d : ℕ} (hf : f ∈ ProjSpace.grading A N d) :
    f ∈ (projPoint ρ (Projectivization.mk ℂ w hw)).asHomogeneousIdeal ↔ evalAt ρ w f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«mem_projPoint» := P2M_GroundTheory_Heights__Heights_mem_projPoint_c1b647c5ed52
