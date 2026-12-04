-- Prove2me | Theorems.hex_49.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_dRep_linear_c87518ef34dc
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_dRep_linear_c87518ef34dc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:58:50.955696+00:00
-- url     : https://prove2.me/theorems/49773308-7d11-5294-ab1c-80c01c84233f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin d Rep linear c87518ef34dc: P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin d Rep linear c87518ef34dc
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin d Rep linear c87518ef34dc construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin d Rep linear c87518ef34dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionAdditive.lean#L51-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionAdditive.lean#L51-L70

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_dRep_linear_c87518ef34dc : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G)
    (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {u v : H} (hu : IsSmoothVec G π u) (hv : IsSmoothVec G π v)
    {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) (hY : Y ∈ HCSS.lieOf G),
    dRep π (X + Y) v = dRep π X v + dRep π Y v ∧ dRep π X (u + v) = dRep π X u + dRep π X v ∧
      ∀ c : ℂ, dRep π X (c • v) = c • dRep π X v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«SmoothLin».«dRep_linear» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_dRep_linear_c87518ef34dc
