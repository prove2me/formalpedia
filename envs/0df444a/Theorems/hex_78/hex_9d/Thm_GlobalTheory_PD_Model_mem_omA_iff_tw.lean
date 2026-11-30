-- Prove2me | Theorems.hex_78.hex_9d.Thm_GlobalTheory_PD_Model_mem_omA_iff_tw
-- name    : GlobalTheory.PD.Model.mem_omA_iff_tw
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:54:11.802893+00:00
-- url     : https://prove2.me/theorems/789dae0d-b694-5695-99c6-2b227ccc7b82
-- title:
--   Model: mem om A iff tw
-- statement:
--   The Model construction uses the mem om A iff tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L263-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L263-L277

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)

theorem GlobalTheory.PD.Model.mem_omA_iff_tw {k F : Type} [Field k] [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)
    (hx : ∀ i, x i ≠ 0) (I : Finset (Fin (d + 1))) (f : F) :
    f ∈ omA k x I ↔ (∏ j, x 0 / x j) * f ∈ tw k x (-((d : ℤ) + 1)) I := by sorry
