-- Prove2me | Theorems.hex_a0.hex_59.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_continuous_exp_smul_real_c3d7fddd04b3
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_continuous_exp_smul_real_c3d7fddd04b3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:16.416701+00:00
-- url     : https://prove2.me/theorems/a059697f-5257-520f-9d6d-5ca0d83fc1c0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA continuous exp smul real c3d7fddd04b3: P2 M Global Theory Companion Theory Hypotheses  HCA continuous exp smul real c3d7fddd04b3
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA continuous exp smul real c3d7fddd04b3 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA continuous exp smul real c3d7fddd04b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L93-L95

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_continuous_exp_smul_real_c3d7fddd04b3 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Continuous fun t : ℝ => NormedSpace.exp (t • X) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«continuous_exp_smul_real» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_continuous_exp_smul_real_c3d7fddd04b3
