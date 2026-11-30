-- Prove2me | Theorems.hex_c1.hex_a9.Thm_GlobalTheory_T_dbar_squared_eq_zero
-- name    : GlobalTheory.T.dbar_squared_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:25:52.515203+00:00
-- url     : https://prove2.me/theorems/c1a9d673-d5c6-4047-8e05-cb0eb56ad939
-- title:
--   T: dbar squared eq zero
-- statement:
--   The T construction uses the dbar squared eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarSquaredEqZeroStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarSquaredEqZeroStatement.lean#L9-L13

import Mathlib
import Definitions.hex_81.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSquaredEqZero
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSquaredEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dbar_squared_eq_zero : ∀ {g : ℕ} (f : (Fin g → ℂ) → Ext (0 + 0 + g))
    (hf1 : ∀ v, Differentiable ℝ (fun z => d01 f z v))
    (hsym : ∀ z v w, d01 (fun z' => d01 f z' v) z w = d01 (fun z' => d01 f z' w) z v)
    (z : Fin g → ℂ), dbarF (dbarF f) z = 0 := by sorry
