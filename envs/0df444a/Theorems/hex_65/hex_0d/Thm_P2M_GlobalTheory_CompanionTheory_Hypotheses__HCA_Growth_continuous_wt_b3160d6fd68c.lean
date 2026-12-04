-- Prove2me | Theorems.hex_65.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_continuous_wt_b3160d6fd68c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_continuous_wt_b3160d6fd68c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:42.490478+00:00
-- url     : https://prove2.me/theorems/650d0983-eb45-552a-8dbe-6102703b7456
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth continuous wt b3160d6fd68c: P2 M Global Theory Companion Theory Hypotheses  HCA Growth continuous wt b3160d6fd68c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth continuous wt b3160d6fd68c construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth continuous wt b3160d6fd68c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L136-L137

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_continuous_wt_b3160d6fd68c : Continuous (wt : Matrix (Fin n) (Fin n) ℂ → ℝ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«continuous_wt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_continuous_wt_b3160d6fd68c
