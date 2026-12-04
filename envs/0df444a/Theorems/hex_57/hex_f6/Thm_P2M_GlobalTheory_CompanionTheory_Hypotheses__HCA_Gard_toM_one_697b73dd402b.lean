-- Prove2me | Theorems.hex_57.hex_f6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_one_697b73dd402b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_one_697b73dd402b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:20.468594+00:00
-- url     : https://prove2.me/theorems/57f6d8e4-1854-528d-8ce0-36771d9aa602
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M one 697b73dd402b: P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M one 697b73dd402b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M one 697b73dd402b construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M one 697b73dd402b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L77-L77

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
import Theorems.hex_11.hex_f4.Thm_CompanionTheory_D_gk_admitted_Gard_toM_one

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_one_697b73dd402b : toM (1 : GT hG hcl) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Gard».«toM_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_one_697b73dd402b
