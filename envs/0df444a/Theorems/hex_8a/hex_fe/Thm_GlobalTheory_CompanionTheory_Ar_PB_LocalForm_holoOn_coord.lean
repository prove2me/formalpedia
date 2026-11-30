-- Prove2me | Theorems.hex_8a.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_PB_LocalForm_holoOn_coord
-- name    : GlobalTheory.CompanionTheory.Ar.PB.LocalForm.holoOn_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:47:23.237137+00:00
-- url     : https://prove2.me/theorems/8afe9a82-d3c7-5bdc-8979-cc4fb9d15089
-- title:
--   Local Form: holo On coord
-- statement:
--   The Local Form construction uses the holo On coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsSncAdaptedChartAtPoint.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsSncAdaptedChartAtPoint.lean#L10-L14

import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_82.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSncAdaptedChartAtPoint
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.LocalForm

theorem GlobalTheory.CompanionTheory.Ar.PB.LocalForm.holoOn_coord {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hψ : IsCompatChart A ψ) (i : Fin e) :
    A.HoloOn ψ.source (fun y => ψ y i) := by sorry
