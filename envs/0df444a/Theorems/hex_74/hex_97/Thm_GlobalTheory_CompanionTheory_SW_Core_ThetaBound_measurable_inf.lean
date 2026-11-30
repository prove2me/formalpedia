-- Prove2me | Theorems.hex_74.hex_97.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_measurable_inf
-- name    : GlobalTheory.CompanionTheory.SW.Core.ThetaBound.measurable_inf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:57:43.487523+00:00
-- url     : https://prove2.me/theorems/7497136d-ea74-59c5-8c69-d2d126687d1c
-- title:
--   Theta Bound: measurable inf
-- statement:
--   The Theta Bound construction uses the measurable inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaAverageExpectedCount.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaAverageExpectedCount.lean#L127-L132

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.Core.ThetaBound.measurable_inf {Ω : Type} [MeasurableSpace Ω] {gi : Ω → InfinitePlace F → Matrix ι ι ℝ}
    (h : ∀ w i j, Measurable fun ω => gi ω w i j) (ρ : InfinitePlace F → (F →+* ℝ)) (x : ι → F) :
    Measurable fun ω => (fun w => gi ω w *ᵥ fun j => ρ w (x j) : InfinitePlace F → ι → ℝ) := by sorry
