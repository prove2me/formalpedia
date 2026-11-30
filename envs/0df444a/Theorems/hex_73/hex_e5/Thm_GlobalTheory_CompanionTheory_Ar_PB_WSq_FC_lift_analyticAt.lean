-- Prove2me | Theorems.hex_73.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_lift_analyticAt
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.lift_analyticAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:46.151701+00:00
-- url     : https://prove2.me/theorems/73e52407-3221-5e73-b350-606861e1f993
-- title:
--   FC: lift analytic At
-- statement:
--   The FC construction uses the lift analytic At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BaseChartHolomorphicComposition.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BaseChartHolomorphicComposition.lean#L12-L27

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_da.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicComposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.lift_analyticAt {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {n e : ℕ}
    (R : AnLogRes P J n) {V : Set (Fin e → ℂ)} {bp : (Fin e → ℂ) → R.X} (hV : IsOpen V) (hc : ContinuousOn bp V)
    (ha : ∀ k, AnalyticOnNhd ℂ (R.A.chart k ∘ bp) (V ∩ bp ⁻¹' (R.A.chart k).source)) {u₀ : Fin e → ℂ} (hu : u₀ ∈ V)
    (p : Σ k, ι k) : AnalyticAt ℂ (fun u => R.lift (bp u₀) (bp u) p) u₀ := by sorry
