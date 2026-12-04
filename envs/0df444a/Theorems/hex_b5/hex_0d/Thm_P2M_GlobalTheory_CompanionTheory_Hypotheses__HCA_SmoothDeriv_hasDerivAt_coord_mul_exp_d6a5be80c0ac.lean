-- Prove2me | Theorems.hex_b5.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_hasDerivAt_coord_mul_exp_d6a5be80c0ac
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_hasDerivAt_coord_mul_exp_d6a5be80c0ac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:04:24.135902+00:00
-- url     : https://prove2.me/theorems/b50d57b0-f578-59de-a36c-6b0b38edfb97
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv has Deriv At coord mul exp d6a5be80c0ac: P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv has Deriv At coord mul exp d6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv has Deriv At coord mul exp d6a5be80c0ac construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv has Deriv At coord mul exp d6a5be80c0ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionOfSmoothVector.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionOfSmoothVector.lean#L22-L26

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Theorems.hex_a8.hex_a7.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_coord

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.SmoothDeriv
open scoped Matrix.Norms.Operator
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_hasDerivAt_coord_mul_exp_d6a5be80c0ac (g X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => coord (g * NormedSpace.exp (t • X))) (coord (g * X)) 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«SmoothDeriv».«hasDerivAt_coord_mul_exp» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_hasDerivAt_coord_mul_exp_d6a5be80c0ac
