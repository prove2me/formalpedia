-- Prove2me | Theorems.hex_80.hex_dc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_inner_conj_73d3e2ee88f5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_inner_conj_73d3e2ee88f5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:04:15.144714+00:00
-- url     : https://prove2.me/theorems/80dc8bc7-6326-510a-9755-aec84355ff12
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis inner conj 73d3e2ee88f5: P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis inner conj 73d3e2ee88f5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis inner conj 73d3e2ee88f5 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis inner conj 73d3e2ee88f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L30-L42

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_d6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosed
import Definitions.hex_5b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsBasisLieOfOrthogonal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.InvBasis
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_inner_conj_73d3e2ee88f5 {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ⟪vecOf (k * X * k⁻¹), vecOf (k * Y * k⁻¹)⟫_ℝ = ⟪vecOf X, vecOf Y⟫_ℝ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«InvBasis».«inner_conj» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_inner_conj_73d3e2ee88f5
