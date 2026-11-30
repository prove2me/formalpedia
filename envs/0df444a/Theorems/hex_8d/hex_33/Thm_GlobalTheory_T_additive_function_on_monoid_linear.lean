-- Prove2me | Theorems.hex_8d.hex_33.Thm_GlobalTheory_T_additive_function_on_monoid_linear
-- name    : GlobalTheory.T.additive_function_on_monoid_linear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:30.560446+00:00
-- url     : https://prove2.me/theorems/8d3371b7-4867-4232-93c9-c945adf60bbc
-- title:
--   T: additive function on monoid linear
-- statement:
--   The T construction uses the additive function on monoid linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFunctionOnMonoidLinearStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFunctionOnMonoidLinearStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ff.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionOnMonoidLinear
import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_54.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionOnMonoidLinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.additive_function_on_monoid_linear : ∀ (ι : Type) [Fintype ι] (S : Set (ι → ℕ)) (c : (ι → ℕ) → ℝ), (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∧ c (x + y) = c x + c y) → ∃ κ : ι → ℝ, ∀ x ∈ S, c x = ∑ i, (x i : ℝ) * κ i := by sorry
