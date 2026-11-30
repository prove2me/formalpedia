-- Prove2me | Theorems.hex_87.hex_91.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Giv_tailLogBound_of___eq_e19870844e96
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Giv_tailLogBound_of___eq_e19870844e96
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:18.756613+00:00
-- url     : https://prove2.me/theorems/8791e19a-f57c-5a5d-8a60-25f7b7e5823c
-- title:
--   P2 M Global Theory Companion Theory Ar Giv tail Log Bound of   eq e19870844e96: P2 M Global Theory Companion Theory Ar Giv tail Log Bound of   eq e19870844e96
-- statement:
--   The P2 M Global Theory Companion Theory Ar Giv tail Log Bound of   eq e19870844e96 construction uses the P2 M Global Theory Companion Theory Ar Giv tail Log Bound of   eq e19870844e96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedEnergyUniformBound.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedEnergyUniformBound.lean#L16-L30

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_25.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_TailBound
import Definitions.hex_d7.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Assembly
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
import Definitions.hex_02.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LemmaETailMass
import Definitions.hex_df.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit

theorem P2M_GlobalTheory_CompanionTheory_Ar_Giv_tailLogBound_of___eq_e19870844e96 {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Yo : Set X) (r : X → ℝ) {Φ Ψ : Fin e → LocPot X} (h : ∀ i, (Φ i).φ = (Ψ i).φ) (CE : ℝ)
    (H : TailLogBound A Yo r Φ CE) : TailLogBound A Yo r Ψ CE := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Giv».«tailLogBound_of_φ_eq» := P2M_GlobalTheory_CompanionTheory_Ar_Giv_tailLogBound_of___eq_e19870844e96
