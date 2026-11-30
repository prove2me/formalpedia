-- Prove2me | Theorems.hex_64.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Orb_upV_scale
-- name    : GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb.upV_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:53:59.571136+00:00
-- url     : https://prove2.me/theorems/64b1b1b3-d288-527d-97f2-c8953a2e815e
-- title:
--   Orb: up V scale
-- statement:
--   The Orb construction uses the up V scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameDataLocalNormComparison.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameDataLocalNormComparison.lean#L23-L28

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_c4.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionStatement
import Definitions.hex_82.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSeventh
import Definitions.hex_ce.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PMatStepColsEntry
import Definitions.hex_e9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalNormComparison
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb.upV_scale {κ : Kk → K} {v : (Σ k, ιk k) → (Σ k, ι k)} (hb : IsBlockMap κ v) (z : (Σ k, ιk k) → ℂ) (c : Kk → ℂ)
    (k₀ : Kk) (m : ι (κ k₀)) :
    upV v (fun p => c p.1 * z p) ⟨κ k₀, m⟩ = c k₀ * upV v z ⟨κ k₀, m⟩ := by sorry
