-- Prove2me | Theorems.hex_ac.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNorm_eq_2a3cea08f792
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsNorm_eq_2a3cea08f792
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:26.60794+00:00
-- url     : https://prove2.me/theorems/ac6fe2ae-74bf-44ea-9895-7a9fc079fc2c
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Norm eq 2a3cea08f792: P2 M Ground Theory Heights  Heights CP fs Norm eq 2a3cea08f792
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Norm eq 2a3cea08f792 construction uses the P2 M Ground Theory Heights  Heights CP fs Norm eq 2a3cea08f792 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L66-L76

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsNorm_eq_2a3cea08f792 (x : CP N) (φ : O1 x) (v : Fin (N + 1) → ℂ) (hv : v ∈ tautLine x) (hv0 : v ≠ 0) :
    fsNorm x φ = ‖φ ⟨v, hv⟩‖ / norm2 v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsNorm_eq» := P2M_GroundTheory_Heights__Heights_CP_fsNorm_eq_2a3cea08f792
