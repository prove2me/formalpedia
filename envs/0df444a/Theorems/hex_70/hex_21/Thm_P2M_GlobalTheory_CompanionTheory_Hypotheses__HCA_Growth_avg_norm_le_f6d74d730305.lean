-- Prove2me | Theorems.hex_70.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_norm_le_f6d74d730305
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_norm_le_f6d74d730305
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:04:50.655496+00:00
-- url     : https://prove2.me/theorems/7021a04f-83bb-5e37-a933-c931acba56e5
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth avg norm le f6d74d730305: P2 M Global Theory Companion Theory Hypotheses  HCA Growth avg norm le f6d74d730305
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth avg norm le f6d74d730305 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth avg norm le f6d74d730305 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L69-L76

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
open MeasureTheory GroundTheory.Heights₂.Theta.SecondKind
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {μ : Measure G} {φ B : G → ℝ} {ρ : G → (H →L[ℂ] H)}
variable (hφ : Continuous φ) (hφ0 : ∀ g, 0 < φ g) (hρ : ∀ v, Continuous fun g => ρ g v)
  (hB : Integrable B μ) (hb : ∀ g x y, φ g * (‖ρ g x‖ * ‖ρ g y‖) ≤ B g * (‖x‖ * ‖y‖))
include hφ hφ0 hρ hB hb

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_norm_le_f6d74d730305 (x y : H) : ‖avgForm μ φ ρ x y‖ ≤ (∫ g, B g ∂μ) * ‖x‖ * ‖y‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«avg_norm_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_norm_le_f6d74d730305
