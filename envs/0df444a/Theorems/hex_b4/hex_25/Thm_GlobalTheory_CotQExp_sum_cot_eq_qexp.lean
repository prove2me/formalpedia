-- Prove2me | Theorems.hex_b4.hex_25.Thm_GlobalTheory_CotQExp_sum_cot_eq_qexp
-- name    : GlobalTheory.CotQExp.sum_cot_eq_qexp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:51:39.73813+00:00
-- url     : https://prove2.me/theorems/b425aac0-b6a4-5b79-bb4b-f8d1f59369f4
-- title:
--   Cot QExp: sum cot eq qexp
-- statement:
--   The Cot QExp construction uses the sum cot eq qexp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumPeriodicCotEqQExpansionFourier.lean#L31-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumPeriodicCotEqQExpansionFourier.lean#L31-L67

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPeriodicCotEqQExpansionFourier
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
open GlobalTheory GlobalTheory.CotQExp

theorem GlobalTheory.CotQExp.sum_cot_eq_qexp : ∀ (L : ℕ) (φ : ZMod L → ℂ) (z : ℂ), 0 < L → 0 < z.im → hat φ 0 = 0 →
    ∑ r ∈ Finset.range L, φ r * (π / L * Complex.cot (π * ((z + r) / L))) =
      -2 * π * Complex.I / L *
        ∑' m : ℕ, hat φ (m + 1 : ℕ) * cexp (2 * π * Complex.I * (m + 1 : ℕ) * z / L) := by sorry
