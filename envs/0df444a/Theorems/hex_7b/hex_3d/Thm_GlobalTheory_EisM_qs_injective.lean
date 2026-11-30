-- Prove2me | Theorems.hex_7b.hex_3d.Thm_GlobalTheory_EisM_qs_injective
-- name    : GlobalTheory.EisM.qs_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:52:00.822082+00:00
-- url     : https://prove2.me/theorems/7b3d6c0b-a14b-5529-a2fb-e1dd7d563949
-- title:
--   Eis M: qs injective
-- statement:
--   The Eis M construction uses the qs injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionFunctionInjectiveOfPolynomialGrowth.lean#L56-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionFunctionInjectiveOfPolynomialGrowth.lean#L56-L103

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_5f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionFunctionInjectiveOfPolynomialGrowth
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
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.qs_injective : ∀ a b : ℕ → ℂ, PolyB a → PolyB b → qs a = qs b → a = b := by sorry
