-- Prove2me | Theorems.hex_88.hex_e1.Thm_GlobalTheory_JSW_isBCC_zero_and_add
-- name    : GlobalTheory.JSW.isBCC_zero_and_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T17:50:11.216798+00:00
-- url     : https://prove2.me/theorems/88e1454f-f66c-57af-a938-a9cb86476551
-- title:
--   JSW: is BCC zero and add
-- statement:
--   The JSW construction uses the is BCC zero and add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBoundedContinuousCuspidalAutomorphicZeroAddSmu.lean#L22-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBoundedContinuousCuspidalAutomorphicZeroAddSmu.lean#L22-L51

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_52.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedContinuousCuspidalAutomorphicZeroAddSmu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.isBCC_zero_and_add : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ),
    IsBCC (0 : GA E a → ℂ) ∧
    ∀ (c : ℂ) (F G : GA E a → ℂ), IsBCC F → IsBCC G → IsBCC (c • F + G) := by sorry
