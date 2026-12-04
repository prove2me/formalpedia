-- Prove2me | Theorems.hex_8a.hex_96.Thm_GlobalTheory_CompanionTheory_MeasureTails_tendsto_setLIntegral_diff_compactCovering
-- name    : GlobalTheory.CompanionTheory.MeasureTails.tendsto_setLIntegral_diff_compactCovering
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:41:08.663341+00:00
-- url     : https://prove2.me/theorems/8a963c5e-3aa5-5fad-a368-c121715bd7ca
-- title:
--   Measure Tails: tendsto set LIntegral diff compact Covering
-- statement:
--   The Measure Tails construction uses the tendsto set LIntegral diff compact Covering property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoSetLIntegralDiffCompactCovering.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoSetLIntegralDiffCompactCovering.lean#L8-L33

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoSetLIntegralDiffCompactCovering
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MeasureTails

theorem GlobalTheory.CompanionTheory.MeasureTails.tendsto_setLIntegral_diff_compactCovering
    {α : Type} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [T2Space α]
    [SigmaCompactSpace α] (μ : Measure α) (F : Set α) (h : α → ℝ≥0∞)
    (hfin : ∫⁻ x in F, h x ∂μ < ⊤) :
    Tendsto (fun k : ℕ => ∫⁻ x in F \ compactCovering α k, h x ∂μ) atTop (𝓝 0) := by sorry
