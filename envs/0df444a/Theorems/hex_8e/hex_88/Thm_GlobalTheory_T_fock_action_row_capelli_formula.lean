-- Prove2me | Theorems.hex_8e.hex_88.Thm_GlobalTheory_T_fock_action_row_capelli_formula
-- name    : GlobalTheory.T.fock_action_row_capelli_formula
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:30:17.547761+00:00
-- url     : https://prove2.me/theorems/8e8897f1-701c-5df6-8981-4b97e1bbc96e
-- title:
--   T: fock action row capelli formula
-- statement:
--   The T construction uses the fock action row capelli formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionRowCapelliFormulaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionRowCapelliFormulaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_15.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormula
import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_8e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fock_action_row_capelli_formula : ∀ (P Q R S : ℕ) (f : Formalism.BasicNotions.TH.Pol P Q R S), (∀ l ∈ f.vars, Formalism.BasicNotions.TH.linePos l = true) → (∀ c d : Fin R, Formalism.BasicNotions.TH.fockAct2 P Q R S (Formalism.BasicNotions.TH.Eab (.inl c) (.inl d)) f = GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c d f + (if c = d then (((P : ℂ) - Q) / 2) else 0) • f) ∧ (∀ c d : Fin S, Formalism.BasicNotions.TH.fockAct2 P Q R S (Formalism.BasicNotions.TH.Eab (.inr c) (.inr d)) f = GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) c d f + (if c = d then (((Q : ℂ) - P) / 2) else 0) • f) := by sorry
