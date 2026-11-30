-- Prove2me | Theorems.hex_d6.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_X_projectiveLine_206e4f09bc64
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_X_projectiveLine_206e4f09bc64
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:56:25.038479+00:00
-- url     : https://prove2.me/theorems/d62826c3-8cc5-5f86-bd52-ce9e8b0fedf7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog X projective Line 206e4f09bc64: P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog X projective Line 206e4f09bc64
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog X projective Line 206e4f09bc64 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog X projective Line 206e4f09bc64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsKoszulCech.lean#L189-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsKoszulCech.lean#L189-L197

import Mathlib
import Definitions.hex_d9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenKoszulStep
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open KoszulCech
open KoszulCech

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_X_projectiveLine_206e4f09bc64 (j : Fin 2) : IsMultiHomog (X ⟨(), j⟩ : MRingOver ℚ (GlobalTheory (Fin 2))) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isMultiHomog_X_projectiveLine» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_X_projectiveLine_206e4f09bc64
