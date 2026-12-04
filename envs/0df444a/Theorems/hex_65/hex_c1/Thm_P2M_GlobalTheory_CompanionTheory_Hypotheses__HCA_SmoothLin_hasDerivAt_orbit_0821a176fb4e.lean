-- Prove2me | Theorems.hex_65.hex_c1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_hasDerivAt_orbit_0821a176fb4e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_hasDerivAt_orbit_0821a176fb4e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:14.391471+00:00
-- url     : https://prove2.me/theorems/65c100af-67e9-5c56-ade8-be4751307a3d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin has Deriv At orbit 0821a176fb4e: P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin has Deriv At orbit 0821a176fb4e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin has Deriv At orbit 0821a176fb4e construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin has Deriv At orbit 0821a176fb4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionAdditive.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionAdditive.lean#L27-L43

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_fa.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditive
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.SmoothLin
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_hasDerivAt_orbit_0821a176fb4e {G : Set (Matrix (Fin n) (Fin n) ℂ)} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}
    {F : (Fin n → Fin n → ℂ) → H} (hF : ContDiff ℝ ∞ F) (hFG : ∀ z, Matrix.of z ∈ G → π (Matrix.of z) v = F z)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) :
    HasDerivAt (fun t : ℝ => π (NormedSpace.exp (t • X)) v)
      (fderiv ℝ F (Matrix.of.symm (1 : Matrix (Fin n) (Fin n) ℂ)) (Matrix.of.symm X)) 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«SmoothLin».«hasDerivAt_orbit» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_hasDerivAt_orbit_0821a176fb4e
