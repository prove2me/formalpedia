-- Prove2me | Theorems.hex_4f.hex_23.Thm_GlobalTheory_T_det_eq_norm_mul_of_selfDual_same_signature
-- name    : GlobalTheory.T.det_eq_norm_mul_of_selfDual_same_signature
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:29:16.519487+00:00
-- url     : https://prove2.me/theorems/4f23f9c5-efd1-5d81-8e7a-99e00e74b4bd
-- title:
--   T: det eq norm mul of self Dual same signature
-- statement:
--   The T construction uses the det eq norm mul of self Dual same signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DetEqNormMulOfSelfDualSameSignatureStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DetEqNormMulOfSelfDualSameSignatureStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetEqNormMulOfSelfDualSameSignature
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_13.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetEqNormMulOfSelfDualSameSignatureStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] IsCMField.starRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.det_eq_norm_mul_of_selfDual_same_signature : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ W₁ W₂ : HSpace E, W₁.SigOK → W₂.SigOK → W₁.rank = W₂.rank → (∀ τ, W₁.sig τ = W₂.sig τ) → ∃ z : E, W₂.gram.det = z * star z * W₁.gram.det := by sorry
