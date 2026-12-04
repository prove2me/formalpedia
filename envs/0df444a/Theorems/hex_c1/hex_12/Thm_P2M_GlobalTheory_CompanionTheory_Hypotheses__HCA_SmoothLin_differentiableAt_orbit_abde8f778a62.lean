-- Prove2me | Theorems.hex_c1.hex_12.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_differentiableAt_orbit_abde8f778a62
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_differentiableAt_orbit_abde8f778a62
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:04:31.841348+00:00
-- url     : https://prove2.me/theorems/c112d29a-6245-5a82-bf2c-7a3ae88f6029
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin differentiable At orbit abde8f778a62: P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin differentiable At orbit abde8f778a62
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin differentiable At orbit abde8f778a62 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin differentiable At orbit abde8f778a62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionAdditive.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionAdditive.lean#L45-L49

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_fa.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditive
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_differentiableAt_orbit_abde8f778a62 {G : Set (Matrix (Fin n) (Fin n) ℂ)} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    {v : H} (hv : IsSmoothVec G π v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) :
    DifferentiableAt ℝ (fun t : ℝ => π (NormedSpace.exp (t • X)) v) 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«SmoothLin».«differentiableAt_orbit» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_differentiableAt_orbit_abde8f778a62
