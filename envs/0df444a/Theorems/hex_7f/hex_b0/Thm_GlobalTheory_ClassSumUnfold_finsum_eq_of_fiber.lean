-- Prove2me | Theorems.hex_7f.hex_b0.Thm_GlobalTheory_ClassSumUnfold_finsum_eq_of_fiber
-- name    : GlobalTheory.ClassSumUnfold.finsum_eq_of_fiber
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:48:41.143052+00:00
-- url     : https://prove2.me/theorems/7fb02d03-2972-544d-9fe7-b481d17b8a11
-- title:
--   Class Sum Unfold: finsum eq of fiber
-- statement:
--   The Class Sum Unfold construction uses the finsum eq of fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldDoubleCosetClassSumToSubgroup.lean#L11-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldDoubleCosetClassSumToSubgroup.lean#L11-L46

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldDoubleCosetClassSumToSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
noncomputable section
open GlobalTheory GlobalTheory.ClassSumUnfold
open Function

theorem GlobalTheory.ClassSumUnfold.finsum_eq_of_fiber {α β : Type} (Φ : α → β) (hΦ : Surjective Φ) (w : α → ℂ) (g : β → ℂ)
    (hfib : ∀ b, (Φ ⁻¹' {b}).Finite) (hw : (support w).Finite)
    (hwg : ∀ a, w a * ((Φ ⁻¹' {Φ a}).ncard : ℂ) = g (Φ a)) : ∑ᶠ a, w a = ∑ᶠ b, g b := by sorry
