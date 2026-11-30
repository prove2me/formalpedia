-- Prove2me | Theorems.hex_92.hex_d8.Thm_GlobalTheory_EisM_FormalId_mul_lin
-- name    : GlobalTheory.EisM.FormalId.mul_lin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:51:44.304539+00:00
-- url     : https://prove2.me/theorems/92d858ee-7476-5d5e-8c74-3e447bae721a
-- title:
--   Formal Id: mul lin
-- statement:
--   The Formal Id construction uses the mul lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffHeckeUVCauchyProductIdentities.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffHeckeUVCauchyProductIdentities.lean#L54-L59

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentities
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
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.FormalId
variable {R : Type} [CommRing R]

theorem GlobalTheory.EisM.FormalId.mul_lin (a b b' : ℕ → R) (c c' : R) :
    mul a (c • b + c' • b') = c • mul a b + c' • mul a b' := by sorry
