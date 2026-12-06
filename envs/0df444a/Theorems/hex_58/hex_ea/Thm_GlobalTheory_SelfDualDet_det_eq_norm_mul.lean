-- Prove2me | Theorems.hex_58.hex_ea.Thm_GlobalTheory_SelfDualDet_det_eq_norm_mul
-- name    : GlobalTheory.SelfDualDet.det_eq_norm_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:51:42.499684+00:00
-- url     : https://prove2.me/theorems/58ea1809-0276-5c6b-bbf0-3c9b72d489e7
-- title:
--   Self Dual Det: det eq norm mul
-- statement:
--   The Self Dual Det construction uses the det eq norm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DetEqNormMulOfSelfDualSameSignature.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DetEqNormMulOfSelfDualSameSignature.lean#L70-L78

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_3a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetEqNormMulOfSelfDualSameSignature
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
open scoped Matrix ComplexConjugate
attribute [local instance] IsCMField.starRing
open GlobalTheory GlobalTheory.SelfDualDet
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.LocalConjugacy GlobalTheory.LocalLattice
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.SelfDualDet.det_eq_norm_mul : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ W₁ W₂ : HSpace E, W₁.SigOK → W₂.SigOK → W₁.rank = W₂.rank → (∀ τ, W₁.sig τ = W₂.sig τ) → ∃ z : E, W₂.gram.det = z * star z * W₁.gram.det := by sorry
