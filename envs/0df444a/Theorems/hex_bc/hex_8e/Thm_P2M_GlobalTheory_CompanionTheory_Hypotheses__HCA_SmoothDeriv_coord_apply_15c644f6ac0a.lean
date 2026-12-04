-- Prove2me | Theorems.hex_bc.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_coord_apply_15c644f6ac0a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_coord_apply_15c644f6ac0a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:04:31.427491+00:00
-- url     : https://prove2.me/theorems/bc8e9ff6-637a-5559-914a-612a2441825a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv coord apply 15c644f6ac0a: P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv coord apply 15c644f6ac0a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv coord apply 15c644f6ac0a construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv coord apply 15c644f6ac0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionOfSmoothVector.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionOfSmoothVector.lean#L20-L20

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_coord_apply_15c644f6ac0a (A : Matrix (Fin n) (Fin n) ℂ) : coord A = Matrix.of.symm A := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«SmoothDeriv».«coord_apply» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_coord_apply_15c644f6ac0a
