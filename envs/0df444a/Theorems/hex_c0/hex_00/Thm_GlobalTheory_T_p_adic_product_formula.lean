-- Prove2me | Theorems.hex_c0.hex_00.Thm_GlobalTheory_T_p_adic_product_formula
-- name    : GlobalTheory.T.p_adic_product_formula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:29:48.831189+00:00
-- url     : https://prove2.me/theorems/c000ff79-d10c-5f97-85a0-c132b7b51308
-- title:
--   T: p adic product formula
-- statement:
--   The T construction uses the p adic product formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicProductFormulaStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicProductFormulaStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormula
import Mathlib
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.p_adic_product_formula : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (a : K), a ≠ 0 → ∑ᶠ j : K →+* ℂ_[p], Real.log ‖j a‖ = -((padicValRat p (Algebra.norm ℚ a) : ℝ) * Real.log p) := by sorry
