-- Prove2me | Theorems.hex_b2.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Frame_exists_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Frame.exists_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:40:27.698121+00:00
-- url     : https://prove2.me/theorems/b281f7b1-4dac-4989-85da-c39919353fe6
-- title:
--   Frame: exists frame
-- statement:
--   The Frame construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SymplecticPolydiscPeriodBasis.lean#L151-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SymplecticPolydiscPeriodBasis.lean#L151-L163

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_ac.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PInjective
import Definitions.hex_f0.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSymplecticBasisLagrangianBetween
import Definitions.hex_45.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticUnipotentShape
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix Metric GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Frame
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]

theorem GlobalTheory.CompanionTheory.Ar.Flat.Frame.exists_frame (L : LogPeriods n a g Λ) (c : Fin g → Λ)
    (hc : ∀ i, ∃ k : ℤ, k ≠ 0 ∧ k • c i ∈ L.W) :
    ∃ A : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) (ball 0 1)) ∧
      ∀ w ∈ logCover L.a_le, ∀ i k, L.P w (c i) k = A (expCover a w) i k := by sorry
