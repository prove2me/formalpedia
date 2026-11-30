-- Prove2me | Theorems.hex_a0.hex_99.Thm_UpperTheory_TNZ_TensorVector_tprod_ne_zero
-- name    : UpperTheory.TNZ.TensorVector.tprod_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:39:28.976072+00:00
-- url     : https://prove2.me/theorems/a099f39d-ba4d-56e5-99c5-4048b8d5a138
-- title:
--   Tensor Vector: tprod ne zero
-- statement:
--   The Tensor Vector construction uses the tprod ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/TensorVector.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/TensorVector.lean#L14-L23

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_60.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.TensorVector

theorem UpperTheory.TNZ.TensorVector.tprod_ne_zero {ι : Type} [Fintype ι] {X : ι → Type} [∀ a, AddCommGroup (X a)]
    [∀ a, Module ℂ (X a)] (x : ∀ a, X a) (hx : ∀ a, x a ≠ 0) :
    PiTensorProduct.tprod ℂ x ≠ 0 := by sorry
