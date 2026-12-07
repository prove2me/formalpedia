-- Prove2me | Theorems.hex_b2.hex_5e.Thm_GlobalTheory_BcUnique_smoothOn_extend_sphere
-- name    : GlobalTheory.BcUnique.smoothOn_extend_sphere
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:29:38.243462+00:00
-- url     : https://prove2.me/theorems/b25e74d1-473a-5c03-90e8-24efeef59555
-- title:
--   Bc Unique: smooth On extend sphere
-- statement:
--   The Bc Unique construction uses the smooth On extend sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothPullbackFunctionFamilyAtlas.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothPullbackFunctionFamilyAtlas.lean#L56-L63

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_01.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPullbackFunctionFamilyAtlas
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
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.smoothOn_extend_sphere : ∀ (M : Type) [TopologicalSpace M] (A : HolAtlas M 1) (φ : ℂ → ℝ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ → (famAtlas A).SmoothOn univ fun y => ((y.2.elim 0 φ : ℝ) : ℂ) := by sorry
