-- Prove2me | Theorems.hex_b1.hex_7a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_exists_avg_op_9e904b9362a1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_exists_avg_op_9e904b9362a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:05:44.176483+00:00
-- url     : https://prove2.me/theorems/b17a96c4-6a5a-5571-8a70-23b6dc79fab9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Gard exists avg op 9e904b9362a1: P2 M Global Theory Companion Theory Hypotheses  HCA Gard exists avg op 9e904b9362a1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Gard exists avg op 9e904b9362a1 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Gard exists avg op 9e904b9362a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L21-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L21-L49

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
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
open MeasureTheory Topology Set Filter CompanionTheory.D.gk.admitted.Gard
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Gard
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [LocallyCompactSpace Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_exists_avg_op_9e904b9362a1 (ρ : Γ → H →L[ℂ] H) (hρ : ∀ u, Continuous fun x => ρ x u) {w : Γ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ T : H →L[ℂ] H, ∀ u, T u = ∫ x, w x • ρ x u ∂μ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Gard».«exists_avg_op» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_exists_avg_op_9e904b9362a1
