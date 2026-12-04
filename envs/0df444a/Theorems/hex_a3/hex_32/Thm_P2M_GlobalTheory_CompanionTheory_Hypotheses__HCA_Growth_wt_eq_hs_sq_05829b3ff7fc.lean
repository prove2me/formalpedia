-- Prove2me | Theorems.hex_a3.hex_32.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_eq_hs_sq_05829b3ff7fc
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_eq_hs_sq_05829b3ff7fc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:47:42.73317+00:00
-- url     : https://prove2.me/theorems/a3326293-2dfb-56ff-b31f-17aaca8a9a4d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt eq hs sq 05829b3ff7fc: P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt eq hs sq 05829b3ff7fc
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt eq hs sq 05829b3ff7fc construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth wt eq hs sq 05829b3ff7fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L118-L119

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_eq_hs_sq_05829b3ff7fc (g : Matrix (Fin n) (Fin n) ℂ) : wt g = UnitaryRecombination.hs g ^ 2 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«wt_eq_hs_sq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_eq_hs_sq_05829b3ff7fc
