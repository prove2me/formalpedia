-- Prove2me | Theorems.hex_9e.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_eq_c18037e5db90
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_eq_c18037e5db90
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:42:09.218686+00:00
-- url     : https://prove2.me/theorems/9e8b4c92-555a-40f6-af66-882c57d70f12
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Volume Density eq c18037e5db90: P2 M Ground Theory Heights  Heights CP fs Volume Density eq c18037e5db90
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Volume Density eq c18037e5db90 construction uses the P2 M Ground Theory Heights  Heights CP fs Volume Density eq c18037e5db90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L214-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L214-L219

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_eq_c18037e5db90 (i : Fin (N + 1)) (z : Fin N → ℂ) :
    fsVolumeDensity i z = N.factorial / (Real.pi ^ N * (1 + normSqSum z) ^ (N + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsVolumeDensity_eq» := P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_eq_c18037e5db90
