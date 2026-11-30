-- Prove2me | Theorems.hex_9e.hex_0d.Thm_GlobalTheory_CompanionTheory_RgEisHGood_differentiable_of_pointwise
-- name    : GlobalTheory.CompanionTheory.RgEisHGood.differentiable_of_pointwise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:53.942256+00:00
-- url     : https://prove2.me/theorems/9e0d58c8-3003-5f92-bfbc-a200000151f9
-- title:
--   Rg Eis HGood: differentiable of pointwise
-- statement:
--   The Rg Eis HGood construction uses the differentiable of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightTermGood.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightTermGood.lean#L12-L45

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_e1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightTermGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Metric
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open scoped NNReal Real Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisHGood

theorem GlobalTheory.CompanionTheory.RgEisHGood.differentiable_of_pointwise {K : Type} [TopologicalSpace K] [CompactSpace K] (F : ℂ → C(K, ℂ))
    (hc : Continuous F) (hp : ∀ κ, Differentiable ℂ fun z => F z κ) : Differentiable ℂ F := by sorry
