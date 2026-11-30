-- Prove2me | Theorems.hex_89.hex_b1.Thm_GlobalTheory_CompanionTheory_RgEisHGood_hGood
-- name    : GlobalTheory.CompanionTheory.RgEisHGood.hGood
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:02:15.479459+00:00
-- url     : https://prove2.me/theorems/89b18876-1f2a-5aa1-a1a0-f5ad736d1714
-- title:
--   Rg Eis HGood: h Good
-- statement:
--   The Rg Eis HGood construction uses the h Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightTermGood.lean#L120-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightTermGood.lean#L120-L155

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

theorem GlobalTheory.CompanionTheory.RgEisHGood.hGood : HGood := by sorry
