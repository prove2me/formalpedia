-- Prove2me | Theorems.hex_b4.hex_2d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_norm_exp_smul_le_d4ae81deb904
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_norm_exp_smul_le_d4ae81deb904
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:00.053486+00:00
-- url     : https://prove2.me/theorems/b42d7f92-b6b5-5aaa-8cec-7572700eff0f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth norm exp smul le d4ae81deb904: P2 M Global Theory Companion Theory Hypotheses  HCA Growth norm exp smul le d4ae81deb904
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth norm exp smul le d4ae81deb904 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth norm exp smul le d4ae81deb904 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L150-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L150-L157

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
variable {n : ℕ}
open scoped Matrix.Norms.L2Operator

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_norm_exp_smul_le_d4ae81deb904 (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    ‖NormedSpace.exp (t • X)‖ ≤ Real.exp (|t| * mnorm X) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«norm_exp_smul_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_norm_exp_smul_le_d4ae81deb904
