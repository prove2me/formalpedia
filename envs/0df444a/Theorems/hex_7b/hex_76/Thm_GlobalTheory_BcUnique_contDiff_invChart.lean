-- Prove2me | Theorems.hex_7b.hex_76.Thm_GlobalTheory_BcUnique_contDiff_invChart
-- name    : GlobalTheory.BcUnique.contDiff_invChart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:29:46.536624+00:00
-- url     : https://prove2.me/theorems/7b768bcb-ec9a-53d0-bc69-258ce1e59774
-- title:
--   Bc Unique: cont Diff inv Chart
-- statement:
--   The Bc Unique construction uses the cont Diff inv Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothPullbackFunctionFamilyAtlas.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothPullbackFunctionFamilyAtlas.lean#L10-L35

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

theorem GlobalTheory.BcUnique.contDiff_invChart {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ fun w : ℂ => if w = 0 then 0 else φ w⁻¹ := by sorry
