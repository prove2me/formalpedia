-- Prove2me | Theorems.hex_be.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_contDiff_avg_573d10a5a0d0
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_contDiff_avg_573d10a5a0d0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:05:59.723095+00:00
-- url     : https://prove2.me/theorems/be4aa605-96dd-57a5-a728-4122e138f314
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Gard cont Diff avg 573d10a5a0d0: P2 M Global Theory Companion Theory Hypotheses  HCA Gard cont Diff avg 573d10a5a0d0
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Gard cont Diff avg 573d10a5a0d0 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Gard cont Diff avg 573d10a5a0d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L130-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L130-L142

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
import Theorems.hex_5b.hex_7a.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_avg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
variable {hG : IsLinRed G} {hcl : IsClosed G}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_contDiff_avg_573d10a5a0d0 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (μ : Measure (GT hG hcl)) [IsFiniteMeasureOnCompacts μ]
    (v : GT hG hcl → H) (hv : Continuous v) {f : Matrix (Fin n) (Fin n) ℂ → ℝ}
    {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hf : ContDiff ℝ ∞ f) (hS : IsCompact S) (hd : ∀ B ∈ S, B.det ≠ 0) (hfS : ∀ y, f y ≠ 0 → y ∈ S) :
    ContDiff ℝ ∞ fun g : Matrix (Fin n) (Fin n) ℂ => ∫ x : GT hG hcl, f (toM x⁻¹ * g) • v x ∂μ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Gard».«contDiff_avg» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_contDiff_avg_573d10a5a0d0
