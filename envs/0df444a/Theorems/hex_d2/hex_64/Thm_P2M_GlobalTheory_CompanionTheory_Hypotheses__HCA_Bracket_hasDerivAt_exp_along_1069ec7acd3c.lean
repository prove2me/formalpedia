-- Prove2me | Theorems.hex_d2.hex_64.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_exp_along_1069ec7acd3c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_exp_along_1069ec7acd3c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:28.172039+00:00
-- url     : https://prove2.me/theorems/d264a9a0-dbd1-599d-b83b-5e3d40505ef6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At exp along 1069ec7acd3c: P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At exp along 1069ec7acd3c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At exp along 1069ec7acd3c construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At exp along 1069ec7acd3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L71-L76

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_ee.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutator
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Bracket
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Set (Matrix (Fin n) (Fin n) ℂ)} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}
  {F : (Fin n → Fin n → ℂ) → H}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_exp_along_1069ec7acd3c (hG : IsLinRed G) (hF : ContDiff ℝ ∞ F)
    (hFv : ∀ z, Matrix.of z ∈ G → π (Matrix.of z) v = F z) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ HCSS.lieOf G) :
    HasDerivAt (fun t : ℝ => π (NormedSpace.exp (t • X)) v) (fderiv ℝ F one (rightMul X one)) 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Bracket».«hasDerivAt_exp_along» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_exp_along_1069ec7acd3c
