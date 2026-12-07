-- Prove2me | Theorems.hex_68.hex_e2.Thm_GlobalTheory_T_smooth_pullback_function_family_atlas
-- name    : GlobalTheory.T.smooth_pullback_function_family_atlas
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:32:23.3725+00:00
-- url     : https://prove2.me/theorems/68e28add-99e9-5406-82e8-f8953e89a01a
-- title:
--   T: smooth pullback function family atlas
-- statement:
--   The T construction uses the smooth pullback function family atlas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothPullbackFunctionFamilyAtlasStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothPullbackFunctionFamilyAtlasStatement.lean#L10-L11

import Mathlib
import Definitions.hex_01.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPullbackFunctionFamilyAtlas
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPullbackFunctionFamilyAtlasStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_pullback_function_family_atlas : ∀ (M : Type) [TopologicalSpace M] (A : HolAtlas M 1) (φ : ℂ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → (famAtlas A).SmoothOn univ fun y => ((y.2.elim 0 φ : ℝ) : ℂ) := by sorry
