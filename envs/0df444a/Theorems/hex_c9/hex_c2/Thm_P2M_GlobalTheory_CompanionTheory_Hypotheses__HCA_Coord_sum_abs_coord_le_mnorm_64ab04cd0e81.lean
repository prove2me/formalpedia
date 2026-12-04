-- Prove2me | Theorems.hex_c9.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Coord_sum_abs_coord_le_mnorm_64ab04cd0e81
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Coord_sum_abs_coord_le_mnorm_64ab04cd0e81
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:05:54.3955+00:00
-- url     : https://prove2.me/theorems/c9c2cb6f-a883-5a42-adc6-9c7dbb59e79d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Coord sum abs coord le mnorm 64ab04cd0e81: P2 M Global Theory Companion Theory Hypotheses  HCA Coord sum abs coord le mnorm 64ab04cd0e81
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Coord sum abs coord le mnorm 64ab04cd0e81 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Coord sum abs coord le mnorm 64ab04cd0e81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LinearIndependentCoefficientNormBound.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LinearIndependentCoefficientNormBound.lean#L8-L60

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_5c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LinearIndependentCoefficientNormBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Coord

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Coord_sum_abs_coord_le_mnorm_64ab04cd0e81 {n d : ℕ} (b : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hli : LinearIndependent ℝ b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : Fin d → ℝ, ∑ i, |r i| ≤ D * mnorm (∑ i, r i • b i) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Coord».«sum_abs_coord_le_mnorm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Coord_sum_abs_coord_le_mnorm_64ab04cd0e81
