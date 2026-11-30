-- Prove2me | Theorems.hex_5a.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_pos_bae97233dfca
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_pos_bae97233dfca
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:27.705808+00:00
-- url     : https://prove2.me/theorems/5ae28437-039f-58fc-80d1-2de438979756
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Volume Density pos bae97233dfca: P2 M Ground Theory Heights  Heights CP fs Volume Density pos bae97233dfca
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Volume Density pos bae97233dfca construction uses the P2 M Ground Theory Heights  Heights CP fs Volume Density pos bae97233dfca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L221-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L221-L225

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_pos_bae97233dfca (i : Fin (N + 1)) (z : Fin N → ℂ) : 0 < fsVolumeDensity i z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsVolumeDensity_pos» := P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_pos_bae97233dfca
