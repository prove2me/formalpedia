-- Prove2me | Theorems.hex_7c.hex_05.Thm_GlobalTheory_T_tensor_action_is_lie_action
-- name    : GlobalTheory.T.tensor_action_is_lie_action
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:36:15.963489+00:00
-- url     : https://prove2.me/theorems/7c05a410-e66e-594e-b1d2-0b9dd67ad40f
-- title:
--   T: tensor action is lie action
-- statement:
--   The T construction uses the tensor action is lie action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionIsLieActionStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionIsLieActionStatement.lean#L6-L8

import Mathlib
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_b1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensor_action_is_lie_action : ∀ (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (actW : Mat R S →ₗ[ℂ] Module.End ℂ W),
    IsKLieAct actW → IsKLieAct (tAct k actW) := by sorry
