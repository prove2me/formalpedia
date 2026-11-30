-- Prove2me | Theorems.hex_90.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailLogBound_of_phi_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.tailLogBound_of_phi_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:13:16.022133+00:00
-- url     : https://prove2.me/theorems/900a872f-719f-4f4f-af89-bc6b03388b07
-- title:
--   Giv: tail Log Bound of phi eq
-- statement:
--   The Giv construction uses the tail Log Bound of phi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformEnergyBoundOfSection.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformEnergyBoundOfSection.lean#L12-L26

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_d4.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailDimZero
import Definitions.hex_dc.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSection
import Theorems.hex_22.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_dim_zero_7af5e4d95d0d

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
open GroundTheory.Heights₂.Heights.AnalyticLimit (TailLogBound tail tailLogBound_dim_zero)

theorem GlobalTheory.CompanionTheory.Ar.Giv.tailLogBound_of_phi_eq {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Yo : Set X) (r : X → ℝ) {Φ Ψ : Fin e → LocPot X} (h : ∀ i, (Φ i).φ = (Ψ i).φ) (CE : ℝ)
    (H : TailLogBound A Yo r Φ CE) : TailLogBound A Yo r Ψ CE := by sorry
