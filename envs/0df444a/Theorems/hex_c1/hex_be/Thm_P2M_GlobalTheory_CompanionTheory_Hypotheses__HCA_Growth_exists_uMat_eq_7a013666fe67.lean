-- Prove2me | Theorems.hex_c1.hex_be.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_exists_uMat_eq_7a013666fe67
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_exists_uMat_eq_7a013666fe67
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:14.073633+00:00
-- url     : https://prove2.me/theorems/c1be0cc2-24ee-5ff9-9b13-8da00a382825
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth exists u Mat eq 7a013666fe67: P2 M Global Theory Companion Theory Hypotheses  HCA Growth exists u Mat eq 7a013666fe67
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth exists u Mat eq 7a013666fe67 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth exists u Mat eq 7a013666fe67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L184-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L184-L189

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_exists_uMat_eq_7a013666fe67 {ε : Fin n → Bool} {c : Matrix (Fin n) (Fin n) ℂ} (hc : c ∈ UJset ε) :
    ∃ h : UJ ε, uMat h = c := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«exists_uMat_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_exists_uMat_eq_7a013666fe67
