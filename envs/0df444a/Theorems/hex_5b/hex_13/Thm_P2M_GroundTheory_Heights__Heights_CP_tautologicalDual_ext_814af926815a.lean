-- Prove2me | Theorems.hex_5b.hex_13.Thm_P2M_GroundTheory_Heights__Heights_CP_tautologicalDual_ext_814af926815a
-- name    : P2M_GroundTheory_Heights__Heights_CP_tautologicalDual_ext_814af926815a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:51.009453+00:00
-- url     : https://prove2.me/theorems/5b13434a-9ed2-4c3d-92c9-5fabdfd0bcd7
-- title:
--   P2 M Ground Theory Heights  Heights CP tautological Dual ext 814af926815a: P2 M Ground Theory Heights  Heights CP tautological Dual ext 814af926815a
-- statement:
--   The P2 M Ground Theory Heights  Heights CP tautological Dual ext 814af926815a construction uses the P2 M Ground Theory Heights  Heights CP tautological Dual ext 814af926815a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L78-L85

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

theorem P2M_GroundTheory_Heights__Heights_CP_tautologicalDual_ext_814af926815a (x : CP N) {φ ψ : O1 x} (h : φ ⟨x.rep, rep_mem_tautLine x⟩ = ψ ⟨x.rep, rep_mem_tautLine x⟩) :
    φ = ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«tautologicalDual_ext» := P2M_GroundTheory_Heights__Heights_CP_tautologicalDual_ext_814af926815a
