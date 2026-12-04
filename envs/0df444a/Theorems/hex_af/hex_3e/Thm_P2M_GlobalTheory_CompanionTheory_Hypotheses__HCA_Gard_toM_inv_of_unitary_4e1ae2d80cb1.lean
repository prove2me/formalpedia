-- Prove2me | Theorems.hex_af.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_inv_of_unitary_4e1ae2d80cb1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_inv_of_unitary_4e1ae2d80cb1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:03:27.293647+00:00
-- url     : https://prove2.me/theorems/af3e6137-cba6-5293-b633-babea4afc651
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M inv of unitary 4e1ae2d80cb1: P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M inv of unitary 4e1ae2d80cb1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M inv of unitary 4e1ae2d80cb1 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M inv of unitary 4e1ae2d80cb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L144-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L144-L146

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
import Theorems.hex_24.hex_a8.Thm_CompanionTheory_D_gk_admitted_Gard_toM_inv_of_unitary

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_inv_of_unitary_4e1ae2d80cb1 {k : GT hG hcl} (hk : toM k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    toM k⁻¹ = (toM k)ᴴ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Gard».«toM_inv_of_unitary» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_inv_of_unitary_4e1ae2d80cb1
