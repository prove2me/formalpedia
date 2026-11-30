-- Prove2me | Theorems.hex_62.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_chart_piece
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.cpt_chart_piece
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:04:55.177224+00:00
-- url     : https://prove2.me/theorems/62968a13-9ced-56e1-a7d3-1eb4f04cfbca
-- title:
--   Giv: cpt chart piece
-- statement:
--   The Giv construction uses the cpt chart piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L12-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L12-L62

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal

theorem GlobalTheory.CompanionTheory.Ar.Giv.cpt_chart_piece {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T O C : Set (Fin e → ℂ)} (hT : IsOpen T) {s : (Fin e → ℂ) → X} (hs : ContinuousOn s T)
    {w : (Fin e → ℂ) → ℝ} (hO : MeasurableSet O) (hCm : MeasurableSet C) (hCT : C ⊆ T)
    (hw : ContinuousOn w C) (hw0 : ∀ y ∈ T ∩ O, w y ≤ 0)
    {G : X → ℝ} (hG : Measurable G) (hGz : ∀ y ∈ T, y ∉ O → y ∉ C → G (s y) = 0) :
    (Integrable G (((volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)).map s) ↔
      IntegrableOn (fun y => G (s y) * max (w y) 0) C) ∧
    ∫ x, G x ∂(((volume.restrict T).withDensity fun y => ENNReal.ofReal (w y)).map s) =
      ∫ y in C, G (s y) * max (w y) 0 := by sorry
