-- Prove2me | Theorems.hex_8e.hex_99.Thm_P2M_GlobalTheory_T_summable_periodic_mul_inv_sub_inv_floor__4f50ffdaeeec
-- name    : P2M_GlobalTheory_T_summable_periodic_mul_inv_sub_inv_floor__4f50ffdaeeec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:09:04.567209+00:00
-- url     : https://prove2.me/theorems/8e99115d-a763-5ce2-931c-715b661553d8
-- title:
--   P2 M Global Theory T summable periodic mul inv sub inv floor  4f50ffdaeeec: P2 M Global Theory T summable periodic mul inv sub inv floor  4f50ffdaeeec
-- statement:
--   The P2 M Global Theory T summable periodic mul inv sub inv floor  4f50ffdaeeec construction uses the P2 M Global Theory T summable periodic mul inv sub inv floor  4f50ffdaeeec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummablePeriodicMulInvSubInvFloorStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummablePeriodicMulInvSubInvFloorStatement.lean#L10-L11

import Mathlib
import Definitions.hex_a4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummablePeriodicMulInvSubInvFloor
import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_dd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummablePeriodicMulInvSubInvFloorStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_summable_periodic_mul_inv_sub_inv_floor__4f50ffdaeeec : ∀ (L : ℕ) (φ : ZMod L → ℂ) (z : ℂ), 0 < L → 0 < z.im → Summable (fun d : ℤ => φ d * ((z + d)⁻¹ - (z + (L * (d / L) : ℤ))⁻¹)) := by sorry

alias «GlobalTheory».«T».«summable_periodic_mul_inv_sub_inv_floor'» := P2M_GlobalTheory_T_summable_periodic_mul_inv_sub_inv_floor__4f50ffdaeeec
