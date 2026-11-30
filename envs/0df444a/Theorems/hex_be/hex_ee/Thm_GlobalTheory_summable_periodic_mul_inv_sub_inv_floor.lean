-- Prove2me | Theorems.hex_be.hex_ee.Thm_GlobalTheory_summable_periodic_mul_inv_sub_inv_floor
-- name    : GlobalTheory.summable_periodic_mul_inv_sub_inv_floor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:53:27.297161+00:00
-- url     : https://prove2.me/theorems/beee4ba8-cd16-5abc-830d-92597491b3a0
-- title:
--   Global Theory: summable periodic mul inv sub inv floor
-- statement:
--   The Global Theory construction uses the summable periodic mul inv sub inv floor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummablePeriodicMulInvSubInvFloor.lean#L46-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummablePeriodicMulInvSubInvFloor.lean#L46-L79

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummablePeriodicMulInvSubInvFloor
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
open GlobalTheory

theorem GlobalTheory.summable_periodic_mul_inv_sub_inv_floor :
    ∀ (L : ℕ) (φ : ZMod L → ℂ) (z : ℂ), 0 < L → 0 < z.im →
      Summable (fun d : ℤ => φ d * ((z + d)⁻¹ - (z + (L * (d / L) : ℤ))⁻¹)) := by sorry
