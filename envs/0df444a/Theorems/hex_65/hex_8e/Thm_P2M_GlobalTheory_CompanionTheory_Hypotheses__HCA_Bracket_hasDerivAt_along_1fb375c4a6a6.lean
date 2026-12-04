-- Prove2me | Theorems.hex_65.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_along_1fb375c4a6a6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_along_1fb375c4a6a6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:29:43.293549+00:00
-- url     : https://prove2.me/theorems/658e5c8d-db1a-5c79-8288-70bf5559d1d6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At along 1fb375c4a6a6: P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At along 1fb375c4a6a6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At along 1fb375c4a6a6 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Bracket has Deriv At along 1fb375c4a6a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L55-L69

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_ee.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutator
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_along_1fb375c4a6a6 (hG : IsLinRed G) (hF : ContDiff ℝ ∞ F)
    (hFv : ∀ z, Matrix.of z ∈ G → π (Matrix.of z) v = F z) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ HCSS.lieOf G) {z : Fin n → Fin n → ℂ} (hz : Matrix.of z ∈ G) :
    HasDerivAt (fun t : ℝ => π (Matrix.of z * NormedSpace.exp (t • X)) v)
      (fderiv ℝ F z (rightMul X z)) 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Bracket».«hasDerivAt_along» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_hasDerivAt_along_1fb375c4a6a6
