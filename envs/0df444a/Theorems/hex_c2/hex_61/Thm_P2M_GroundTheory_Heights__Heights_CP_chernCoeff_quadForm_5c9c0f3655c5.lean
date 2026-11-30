-- Prove2me | Theorems.hex_c2.hex_61.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_quadForm_5c9c0f3655c5
-- name    : P2M_GroundTheory_Heights__Heights_CP_chernCoeff_quadForm_5c9c0f3655c5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:54.516124+00:00
-- url     : https://prove2.me/theorems/c2611237-ef6a-4128-974d-cbfff4695d4e
-- title:
--   P2 M Ground Theory Heights  Heights CP chern Coeff quad Form 5c9c0f3655c5: P2 M Ground Theory Heights  Heights CP chern Coeff quad Form 5c9c0f3655c5
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chern Coeff quad Form 5c9c0f3655c5 construction uses the P2 M Ground Theory Heights  Heights CP chern Coeff quad Form 5c9c0f3655c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L152-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L152-L160

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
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
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_chernCoeff_quadForm_5c9c0f3655c5 (i : Fin (N + 1)) (z x : Fin N → ℂ) :
    star x ⬝ᵥ (chernCoeff i z *ᵥ x) = ((1 / (2 * Real.pi * (1 + normSqSum z)) *
      (∑ j, ‖x j‖ ^ 2 - (1 + normSqSum z)⁻¹ * ‖z ⬝ᵥ x‖ ^ 2) : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chernCoeff_quadForm» := P2M_GroundTheory_Heights__Heights_CP_chernCoeff_quadForm_5c9c0f3655c5
