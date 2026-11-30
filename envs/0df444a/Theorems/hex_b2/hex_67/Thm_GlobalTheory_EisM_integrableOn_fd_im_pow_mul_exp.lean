-- Prove2me | Theorems.hex_b2.hex_67.Thm_GlobalTheory_EisM_integrableOn_fd_im_pow_mul_exp
-- name    : GlobalTheory.EisM.integrableOn_fd_im_pow_mul_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:50:48.062246+00:00
-- url     : https://prove2.me/theorems/b267670c-9f19-50ba-8e77-3325a97fc1f8
-- title:
--   Eis M: integrable On fd im pow mul exp
-- statement:
--   The Eis M construction uses the integrable On fd im pow mul exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnFdImPowMulExp.lean#L86-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnFdImPowMulExp.lean#L86-L95

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnFdImPowMulExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.integrableOn_fd_im_pow_mul_exp :
    ∀ (δ : ℝ) (A : ℕ), 0 < δ →
      IntegrableOn (fun τ : ℍ => τ.im ^ A * Real.exp (-δ * τ.im)) ModularGroup.fd := by sorry
