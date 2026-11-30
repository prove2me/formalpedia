-- Prove2me | Theorems.hex_4d.hex_73.Thm_P2M_GroundTheory_Heights__Heights_projPoint_mk_1d6b438f1cac
-- name    : P2M_GroundTheory_Heights__Heights_projPoint_mk_1d6b438f1cac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:41:33.167778+00:00
-- url     : https://prove2.me/theorems/4d73b687-9678-58e9-a1e7-1fcbbdcbeaa5
-- title:
--   P2 M Ground Theory Heights  Heights proj Point mk 1d6b438f1cac: P2 M Ground Theory Heights  Heights proj Point mk 1d6b438f1cac
-- statement:
--   The P2 M Ground Theory Heights  Heights proj Point mk 1d6b438f1cac construction uses the P2 M Ground Theory Heights  Heights proj Point mk 1d6b438f1cac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L141-L148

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

theorem P2M_GroundTheory_Heights__Heights_projPoint_mk_1d6b438f1cac (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (hw : w ≠ 0) :
    projPoint ρ (Projectivization.mk ℂ w hw) = projPointOf ρ w hw := by sorry

alias «GroundTheory».«Heights₂».«Heights».«projPoint_mk» := P2M_GroundTheory_Heights__Heights_projPoint_mk_1d6b438f1cac
