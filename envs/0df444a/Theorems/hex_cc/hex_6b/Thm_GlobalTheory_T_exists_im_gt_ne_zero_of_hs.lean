-- Prove2me | Theorems.hex_cc.hex_6b.Thm_GlobalTheory_T_exists_im_gt_ne_zero_of_hs
-- name    : GlobalTheory.T.exists_im_gt_ne_zero_of_hs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:19:42.02364+00:00
-- url     : https://prove2.me/theorems/cc6bd3ba-4592-539a-ae93-524be9dc6a5a
-- title:
--   T: exists im gt ne zero of hs
-- statement:
--   The T construction uses the exists im gt ne zero of hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FnHasSumNeZeroStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FnHasSumNeZeroStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ee.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHasSumNeZero
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_1d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHasSumNeZeroStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_im_gt_ne_zero_of_hs : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ) (C : ℝ) (φ : ℂ → ℂ) (h : HahnSeries ℚ Ω), Den h → h ≠ 0 → HS ε C φ h → ∃ C' : ℝ, ∀ z : ℂ, C' < z.im → φ z ≠ 0 := by sorry
