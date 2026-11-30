-- Prove2me | Theorems.hex_57.hex_32.Thm_GlobalTheory_EisM_ConjForm_conj_ch
-- name    : GlobalTheory.EisM.ConjForm.conj_ch
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:51:34.209307+00:00
-- url     : https://prove2.me/theorems/5732fc26-c271-5b58-a063-256d0363f5d7
-- title:
--   Conj Form: conj ch
-- statement:
--   The Conj Form construction uses the conj ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormConjugateCoefficientsInvChar.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormConjugateCoefficientsInvChar.lean#L57-L59

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_d4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormConjugateCoefficientsInvChar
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.ConjForm

theorem GlobalTheory.EisM.ConjForm.conj_ch {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℤ) : conj (ch χ d) = ch χ⁻¹ d := by sorry
