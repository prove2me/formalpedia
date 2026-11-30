-- Prove2me | Theorems.hex_88.hex_ad.Thm_GlobalTheory_fn_hsne_pre
-- name    : GlobalTheory.fn_hsne_pre
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:27:17.456049+00:00
-- url     : https://prove2.me/theorems/88ad2b2f-eae2-4e96-ad14-ac85efc26601
-- title:
--   Global Theory: fn hsne pre
-- statement:
--   The Global Theory construction uses the fn hsne pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FnHasSumNeZero.lean#L24-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FnHasSumNeZero.lean#L24-L53

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHasSumReindexNat
import Definitions.hex_5e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumPowerSeriesInvOfConvergentStatement
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCommonDenominatorEqMonomialMulPowerSerStatement
import Definitions.hex_ee.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHasSumNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory

theorem GlobalTheory.fn_hsne_pre (N : ℕ) (hN : 0 < N) (C : ℝ) (x : ℂ) (hx : x ≠ 0)
    (hxr : ‖x‖ < Real.exp (-(2 * Real.pi * C / N))) :
    ∃ z : ℂ, C < z.im ∧ Complex.exp (2 * Real.pi * Complex.I * z / N) = x := by sorry
