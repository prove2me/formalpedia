-- Prove2me | Theorems.hex_80.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_le_4611b16e014f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_le_4611b16e014f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:52.226138+00:00
-- url     : https://prove2.me/theorems/800589fa-c4de-5bd8-bc60-a4042e67be9f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt mul le 4611b16e014f: P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt mul le 4611b16e014f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt mul le 4611b16e014f construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt mul le 4611b16e014f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L146-L148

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_le_4611b16e014f (A h : Matrix (Fin n) (Fin n) ℂ) : wt (A * h) ≤ wt A * ‖h‖ ^ 2 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«wt_mul_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_le_4611b16e014f
