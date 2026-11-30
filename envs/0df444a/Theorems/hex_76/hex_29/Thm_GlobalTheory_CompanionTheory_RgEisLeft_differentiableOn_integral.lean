-- Prove2me | Theorems.hex_76.hex_29.Thm_GlobalTheory_CompanionTheory_RgEisLeft_differentiableOn_integral
-- name    : GlobalTheory.CompanionTheory.RgEisLeft.differentiableOn_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:03:10.739475+00:00
-- url     : https://prove2.me/theorems/7629ce69-cdf5-5726-8a97-0dec5bbcfc6c
-- title:
--   Rg Eis Left: differentiable On integral
-- statement:
--   The Rg Eis Left construction uses the differentiable On integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundaryTermGood.lean#L92-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundaryTermGood.lean#L92-L197

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_8e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryTermGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Metric PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLeft

theorem GlobalTheory.CompanionTheory.RgEisLeft.differentiableOn_integral {T E : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [SecondCountableTopology E] (μ : Measure T) [IsFiniteMeasure μ] {r : T → E} (hr : Continuous r)
    {ζ : ℂ → T → ℂ} (hζ : LeftFam ζ) :
    DifferentiableOn ℂ (fun z => ∫ κ, ζ z κ • r κ ∂μ) {z | z.re < 1 / 2} := by sorry
