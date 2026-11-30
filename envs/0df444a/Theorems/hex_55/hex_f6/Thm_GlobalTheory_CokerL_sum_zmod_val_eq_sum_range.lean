-- Prove2me | Theorems.hex_55.hex_f6.Thm_GlobalTheory_CokerL_sum_zmod_val_eq_sum_range
-- name    : GlobalTheory.CokerL.sum_zmod_val_eq_sum_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T14:00:09.808305+00:00
-- url     : https://prove2.me/theorems/55f6e0ed-4041-4768-a303-ec27457d981d
-- title:
--   Coker L: sum zmod val eq sum range
-- statement:
--   The Coker L construction uses the sum zmod val eq sum range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumIsotypicProjectorsEqId.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumIsotypicProjectorsEqId.lean#L8-L12

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumIsotypicProjectorsEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CokerL

theorem GlobalTheory.CokerL.sum_zmod_val_eq_sum_range {M : Type} [AddCommMonoid M] (e : ℕ) [NeZero e] (f : ℕ → M) :
    ∑ c : ZMod e, f c.val = ∑ i ∈ Finset.range e, f i := by sorry
