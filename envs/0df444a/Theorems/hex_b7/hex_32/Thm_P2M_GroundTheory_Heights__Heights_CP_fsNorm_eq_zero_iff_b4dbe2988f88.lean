-- Prove2me | Theorems.hex_b7.hex_32.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNorm_eq_zero_iff_b4dbe2988f88
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsNorm_eq_zero_iff_b4dbe2988f88
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:30.444738+00:00
-- url     : https://prove2.me/theorems/b732ad08-c9b4-4aa6-ae04-a710d74a5564
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Norm eq zero iff b4dbe2988f88: P2 M Ground Theory Heights  Heights CP fs Norm eq zero iff b4dbe2988f88
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Norm eq zero iff b4dbe2988f88 construction uses the P2 M Ground Theory Heights  Heights CP fs Norm eq zero iff b4dbe2988f88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L87-L95

import Mathlib
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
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
open scoped LinearAlgebra.Projectivization ContDiff
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_fsNorm_eq_zero_iff_b4dbe2988f88 (x : CP N) (φ : O1 x) : fsNorm x φ = 0 ↔ φ = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsNorm_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_CP_fsNorm_eq_zero_iff_b4dbe2988f88
