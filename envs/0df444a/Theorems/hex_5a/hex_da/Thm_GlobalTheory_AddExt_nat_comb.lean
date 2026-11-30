-- Prove2me | Theorems.hex_5a.hex_da.Thm_GlobalTheory_AddExt_nat_comb
-- name    : GlobalTheory.AddExt.nat_comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:53:16.017733+00:00
-- url     : https://prove2.me/theorems/5ada3f2c-3260-4e73-932f-b9cd1315019c
-- title:
--   Add Ext: nat comb
-- statement:
--   The Add Ext construction uses the nat comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFunctionOnMonoidLinear.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFunctionOnMonoidLinear.lean#L8-L31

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

theorem GlobalTheory.AddExt.nat_comb {ι : Type} (S : Set (ι → ℕ)) (c : (ι → ℕ) → ℝ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∧ c (x + y) = c x + c y) {x0 : ι → ℕ} (hx0 : x0 ∈ S)
    (T : Finset S) (n : S → ℕ) :
    x0 + ∑ s ∈ T, n s • (s : ι → ℕ) ∈ S ∧
      c (x0 + ∑ s ∈ T, n s • (s : ι → ℕ)) = c x0 + ∑ s ∈ T, (n s : ℝ) * c s := by sorry
