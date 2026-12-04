-- Prove2me | Theorems.hex_8b.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_exp_le_7a6d4a91811a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_exp_le_7a6d4a91811a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:39.814929+00:00
-- url     : https://prove2.me/theorems/8b3e6945-7612-5ee3-bdfe-4e98bf04ada2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt mul exp le 7a6d4a91811a: P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt mul exp le 7a6d4a91811a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt mul exp le 7a6d4a91811a construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt mul exp le 7a6d4a91811a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L161-L167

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_exp_le_7a6d4a91811a (hn : 0 < n) (A X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    wt (A * NormedSpace.exp (t • X)) ≤ wt A * Real.exp (2 * (|t| * mnorm X)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«wt_mul_exp_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_exp_le_7a6d4a91811a
