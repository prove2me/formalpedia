-- Prove2me | Theorems.hex_8b.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_exists_toM_d77eed911af7
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_exists_toM_d77eed911af7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:03:16.412483+00:00
-- url     : https://prove2.me/theorems/8b8abf49-2c2c-5602-9116-6c066a9744bb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Gard exists to M d77eed911af7: P2 M Global Theory Companion Theory Hypotheses  HCA Gard exists to M d77eed911af7
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Gard exists to M d77eed911af7 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Gard exists to M d77eed911af7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L113-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L113-L113

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
import Theorems.hex_a4.hex_76.Thm_CompanionTheory_D_gk_admitted_Gard_exists_toM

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_exists_toM_d77eed911af7 {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ G) : ∃ x : GT hG hcl, toM x = g := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Gard».«exists_toM» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_exists_toM_d77eed911af7
