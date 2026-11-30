-- Prove2me | Theorems.hex_60.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Frame_det_frame_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Frame.det_frame_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:48:05.707887+00:00
-- url     : https://prove2.me/theorems/60292ec7-fae2-46fd-9106-880fd8cf10c8
-- title:
--   Frame: det frame ne zero
-- statement:
--   The Frame construction uses the det frame ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SymplecticPolydiscPeriodBasis.lean#L217-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SymplecticPolydiscPeriodBasis.lean#L217-L301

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.Frame.det_frame_ne_zero (L : LogPeriods n a g Λ) (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (Q : PeriodPolydisc n a g) (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (ball 0 1)) (hT0 : Q.IsTau0Ext T0)
    (hTa : ∀ i k, L.T i (bas (.inl k)) = bas (.inl k))
    (hTb : ∀ i j, L.T i (bas (.inr j)) = bas (.inr j) + ∑ k, Q.B i j k • bas (.inl k))
    (hAP : ∀ w ∈ logCover L.a_le, ∀ i k, L.P w (bas (.inl i)) k = A (expCover a w) i k)
    (hQP : ∀ w ∈ logCover L.a_le, ∀ j,
      L.P w (bas (.inr j)) = ∑ k, Q.τ w j k • L.P w (bas (.inl k))) :
    (A 0).det ≠ 0 := by sorry
