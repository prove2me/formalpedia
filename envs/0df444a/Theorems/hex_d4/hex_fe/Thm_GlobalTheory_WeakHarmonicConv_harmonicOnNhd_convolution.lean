-- Prove2me | Theorems.hex_d4.hex_fe.Thm_GlobalTheory_WeakHarmonicConv_harmonicOnNhd_convolution
-- name    : GlobalTheory.WeakHarmonicConv.harmonicOnNhd_convolution
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:28:53.058822+00:00
-- url     : https://prove2.me/theorems/d4fed228-231e-5fa7-a91b-75c3681cc00b
-- title:
--   Weak Harmonic Conv: harmonic On Nhd convolution
-- statement:
--   The Weak Harmonic Conv construction uses the harmonic On Nhd convolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L52-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L52-L83

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_e6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.WeakHarmonicConv

theorem GlobalTheory.WeakHarmonicConv.harmonicOnNhd_convolution (u : ℂ → ℝ) (hu : Continuous u)
    (hw : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ w : ℂ, u w * Laplacian.laplacian φ w = 0)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    InnerProductSpace.HarmonicOnNhd
      (MeasureTheory.convolution ψ u (ContinuousLinearMap.lsmul ℝ ℝ) volume) univ := by sorry
