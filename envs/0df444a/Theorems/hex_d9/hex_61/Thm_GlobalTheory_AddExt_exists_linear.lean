-- Prove2me | Theorems.hex_d9.hex_61.Thm_GlobalTheory_AddExt_exists_linear
-- name    : GlobalTheory.AddExt.exists_linear
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:53:46.053275+00:00
-- url     : https://prove2.me/theorems/d9619480-13f7-4aaa-853f-9a737966d2a1
-- title:
--   Add Ext: exists linear
-- statement:
--   The Add Ext construction uses the exists linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFunctionOnMonoidLinear.lean#L57-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFunctionOnMonoidLinear.lean#L57-L86

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_ff.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionOnMonoidLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AddExt

theorem GlobalTheory.AddExt.exists_linear : ∀ (ι : Type) [Fintype ι] (S : Set (ι → ℕ)) (c : (ι → ℕ) → ℝ),
    (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∧ c (x + y) = c x + c y) →
      ∃ κ : ι → ℝ, ∀ x ∈ S, c x = ∑ i, (x i : ℝ) * κ i := by sorry
