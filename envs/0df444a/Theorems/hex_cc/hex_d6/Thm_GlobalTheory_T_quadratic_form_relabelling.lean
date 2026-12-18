-- Prove2me | Theorems.hex_cc.hex_d6.Thm_GlobalTheory_T_quadratic_form_relabelling
-- name    : GlobalTheory.T.quadratic_form_relabelling
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:00.523984+00:00
-- url     : https://prove2.me/theorems/ccd66505-c516-5569-b18c-b09a32d5416d
-- title:
--   T: quadratic form relabelling
-- statement:
--   The T construction uses the quadratic form relabelling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormRelabellingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormRelabellingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormRelabelling
import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_35.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormRelabellingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quadratic_form_relabelling : ∀ (D : D7) (O : Setup D), aeval (fun i => (C (GlobalTheory.RelabDR.sg O i : ℝ) * X (GlobalTheory.RelabDR.ix O i) : MvPolynomial (Letter O.S.Dw ⊕ Letter O.S.Dw) ℝ)) (C (1 / 2 : ℝ) * ∑ l, X (Sum.inr l) ^ 2 - ∑ x, X (Sum.inl x) ^ 2 : MvPolynomial (GlobalTheory.EigWhole.Var O) ℝ) = ∑ z, X (Sum.inr z) ^ 2 - ∑ z, X (Sum.inl z) ^ 2 := by sorry
