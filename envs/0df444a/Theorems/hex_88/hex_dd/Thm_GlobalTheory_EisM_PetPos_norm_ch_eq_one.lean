-- Prove2me | Theorems.hex_88.hex_dd.Thm_GlobalTheory_EisM_PetPos_norm_ch_eq_one
-- name    : GlobalTheory.EisM.PetPos.norm_ch_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:26:43.511972+00:00
-- url     : https://prove2.me/theorems/88dd054e-66f7-5770-be56-82cff4efea6c
-- title:
--   Pet Pos: norm ch eq one
-- statement:
--   The Pet Pos construction uses the norm ch eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HalfPeterssonIntegralSelfNeZeroCuspForm.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HalfPeterssonIntegralSelfNeZeroCuspForm.lean#L39-L56

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_05.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionFunctionInjectiveOfPolynomialGrowthStatement
import Definitions.hex_06.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrablePeterssonIntegrandModerateGrowthStatement
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Definitions.hex_99.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasModerateGrowthQExpansionOfCoeffPolynomialGrowStatement
import Definitions.hex_ed.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralSelfNeZeroCuspForm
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.PetPos

theorem GlobalTheory.EisM.PetPos.norm_ch_eq_one {L N : ℕ} (ε : DirichletCharacter ℂ N) (hNL : N ∣ L) (γ : SL(2, ℤ))
    (hγ : (L : ℤ) ∣ γ 1 0) : ‖ch ε (γ 1 1)‖ = 1 := by sorry
