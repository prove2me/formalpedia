-- Prove2me | Theorems.hex_9d.hex_f0.Thm_GlobalTheory_HermForm_sum_left
-- name    : GlobalTheory.HermForm.sum_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T12:06:52.734305+00:00
-- url     : https://prove2.me/theorems/9df05adb-30a6-5a46-b74b-07c06383dca7
-- title:
--   Herm Form: sum left
-- statement:
--   The Herm Form construction uses the sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemUnitaryGroupIffIsIsometry.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemUnitaryGroupIffIsIsometry.lean#L64-L65

import Mathlib
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory
open GlobalTheory.HermForm
variable {R M N P : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable (h : HermForm R M)

theorem GlobalTheory.HermForm.sum_left {ι : Type*} (s : Finset ι) (f : ι → M) (y : M) :
    h (∑ i ∈ s, f i) y = ∑ i ∈ s, h (f i) y := by sorry
