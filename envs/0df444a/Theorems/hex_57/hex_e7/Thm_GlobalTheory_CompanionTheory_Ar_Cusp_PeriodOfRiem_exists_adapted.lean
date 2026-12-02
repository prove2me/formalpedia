-- Prove2me | Theorems.hex_57.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodOfRiem_exists_adapted
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem.exists_adapted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T17:28:21.838417+00:00
-- url     : https://prove2.me/theorems/57e7bd77-38c0-5dbb-bcbd-aee030d0b394
-- title:
--   Period Of Riem: exists adapted
-- statement:
--   The Period Of Riem construction uses the exists adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicPeriodFamily.lean#L181-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicPeriodFamily.lean#L181-L215

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicPeriodFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem
variable {E : Type} [Field E] [NumberField E] {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem.exists_adapted (B : 𝓞 E →+* Module.End ℂ (Fin g → ℂ)) (ty : Fin g → (E →+* ℂ))
    (hdim : ∀ s : E →+* ℂ, Module.finrank ℂ (HT.eigSp B s) = Nat.card {i // ty i = s}) :
    ∃ u : Fin g → Fin g → ℂ, (∀ i, u i ∈ HT.eigSp B (ty i)) ∧ LinearIndependent ℂ u := by sorry
