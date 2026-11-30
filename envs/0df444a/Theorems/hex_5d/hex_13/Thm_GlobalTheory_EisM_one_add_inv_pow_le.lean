-- Prove2me | Theorems.hex_5d.hex_13.Thm_GlobalTheory_EisM_one_add_inv_pow_le
-- name    : GlobalTheory.EisM.one_add_inv_pow_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:50:44.792784+00:00
-- url     : https://prove2.me/theorems/5d13a519-2d49-5c52-82d9-97d582063589
-- title:
--   Eis M: one add inv pow le
-- statement:
--   The Eis M construction uses the one add inv pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasModerateGrowthQExpansionOfCoeffPolynomialGrow.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasModerateGrowthQExpansionOfCoeffPolynomialGrow.lean#L43-L61

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasModerateGrowthQExpansionOfCoeffPolynomialGrow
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

theorem GlobalTheory.EisM.one_add_inv_pow_le (y : ℝ) (hy : 0 < y) (B : ℕ) :
    (1 + y⁻¹) ^ B ≤ 2 ^ B * (y ^ B + (y ^ B)⁻¹) := by sorry
