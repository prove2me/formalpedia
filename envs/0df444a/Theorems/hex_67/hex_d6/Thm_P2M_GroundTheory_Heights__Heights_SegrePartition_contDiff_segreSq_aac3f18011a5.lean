-- Prove2me | Theorems.hex_67.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SegrePartition_contDiff_segreSq_aac3f18011a5
-- name    : P2M_GroundTheory_Heights__Heights_SegrePartition_contDiff_segreSq_aac3f18011a5
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:33:42.419379+00:00
-- url     : https://prove2.me/theorems/67d68cf8-7245-4dc3-8622-430d6f7b5e2e
-- title:
--   P2 M Ground Theory Heights  Heights Segre Partition cont Diff segre Sq aac3f18011a5: P2 M Ground Theory Heights  Heights Segre Partition cont Diff segre Sq aac3f18011a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Partition cont Diff segre Sq aac3f18011a5 construction uses the P2 M Ground Theory Heights  Heights Segre Partition cont Diff segre Sq aac3f18011a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegrePartition.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegrePartition.lean#L34-L38

import Mathlib
import Definitions.hex_74.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegrePartition
import Definitions.hex_0c.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegrePartition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo (segre)
open GroundTheory.Heights₂.Heights.SegrePartition
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_SegrePartition_contDiff_segreSq_aac3f18011a5 (i : (k : K) → ι k) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : (Σ k, ι k) → ℂ => segreSq z i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegrePartition».«contDiff_segreSq» := P2M_GroundTheory_Heights__Heights_SegrePartition_contDiff_segreSq_aac3f18011a5
