-- Prove2me | Theorems.hex_9f.hex_4f.Thm_GlobalTheory_T_hahnSeries_eq_of_qExpansionSumAbove_eventually_eq
-- name    : GlobalTheory.T.hahnSeries_eq_of_qExpansionSumAbove_eventually_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:17:44.714903+00:00
-- url     : https://prove2.me/theorems/9f4fefef-383c-498e-8980-07568f2910c0
-- title:
--   T: hahn Series eq of q Expansion Sum Above eventually eq
-- statement:
--   The T construction uses the hahn Series eq of q Expansion Sum Above eventually eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesEqOfQExpansionSumAboveEventuallyEqStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesEqOfQExpansionSumAboveEventuallyEqStatement.lean#L12-L13

import Mathlib
import Definitions.hex_5e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesEqOfQExpansionSumAboveEventuallyEq
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesEqOfQExpansionSumAboveEventuallyEqStatement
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

theorem GlobalTheory.T.hahnSeries_eq_of_qExpansionSumAbove_eventually_eq : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ) (C C' C'' : ℝ) (φ φ' : ℂ → ℂ) (h h' : HahnSeries ℚ Ω), Den h → Den h' → HS ε C φ h → HS ε C' φ' h' → (∀ z : ℂ, C'' < z.im → φ z = φ' z) → h = h' := by sorry
