-- Prove2me | Theorems.hex_5d.hex_e8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_hs_le_mnorm_9a383c41d13b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_hs_le_mnorm_9a383c41d13b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:12.854736+00:00
-- url     : https://prove2.me/theorems/5de8cd25-77bc-5e95-9a19-4c092e69fd66
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth hs le mnorm 9a383c41d13b: P2 M Global Theory Companion Theory Hypotheses  HCA Growth hs le mnorm 9a383c41d13b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth hs le mnorm 9a383c41d13b construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth hs le mnorm 9a383c41d13b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L121-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L121-L134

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_hs_le_mnorm_9a383c41d13b (X : Matrix (Fin n) (Fin n) ℂ) : UnitaryRecombination.hs X ≤ mnorm X := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«hs_le_mnorm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_hs_le_mnorm_9a383c41d13b
