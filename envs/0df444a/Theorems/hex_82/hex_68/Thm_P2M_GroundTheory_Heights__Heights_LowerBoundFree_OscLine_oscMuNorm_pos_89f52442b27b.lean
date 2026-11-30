-- Prove2me | Theorems.hex_82.hex_68.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscMuNorm_pos_89f52442b27b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscMuNorm_pos_89f52442b27b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:42.317048+00:00
-- url     : https://prove2.me/theorems/82683a3d-41dc-5a54-aac1-5c7e08821f0c
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line osc Mu Norm pos 89f52442b27b: P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line osc Mu Norm pos 89f52442b27b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line osc Mu Norm pos 89f52442b27b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line osc Mu Norm pos 89f52442b27b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/OscMuLineObjects.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/OscMuLineObjects.lean#L30-L39

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a6.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_OscMuLineObjects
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLine

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscMuNorm_pos_89f52442b27b {z : (Σ _ : Unit, Fin 2) → ℂ} (hz : ∃ i, z ⟨(), i⟩ ≠ 0) : 0 < oscMuNorm z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OscLine».«oscMuNorm_pos» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscMuNorm_pos_89f52442b27b
