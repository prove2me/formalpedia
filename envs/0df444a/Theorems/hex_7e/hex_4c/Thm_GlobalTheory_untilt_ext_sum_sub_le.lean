-- Prove2me | Theorems.hex_7e.hex_4c.Thm_GlobalTheory_untilt_ext_sum_sub_le
-- name    : GlobalTheory.untilt_ext_sum_sub_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:54:01.419671+00:00
-- url     : https://prove2.me/theorems/7e4c2000-28fa-5ee0-b582-e3dae2b466e4
-- title:
--   Global Theory: untilt ext sum sub le
-- statement:
--   The Global Theory construction uses the untilt ext sum sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUntiltExtensionFinsetSumSubLe.lean#L11-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUntiltExtensionFinsetSumSubLe.lean#L11-L59

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_0c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLaws
import Definitions.hex_e6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltSumSubLe
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
import Definitions.hex_39.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUntiltExtensionFinsetSumSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory

theorem GlobalTheory.untilt_ext_sum_sub_le : ∀ (l : ℕ) [Fact l.Prime] (F : Type) [NormedField F] (ι : Fl l →+* F)
    (tsh : F →*₀ ℂ_[l]),
    (∀ z, ‖tsh z‖ = ‖z‖) → (∀ x, tsh (ι x) = sh x) → (∀ z : F, ‖z‖ ≤ 1 → ∃ x, ι x = z) →
    ∀ (α : Type) (s : Finset α) (z : α → F) (R : ℝ), 0 ≤ R → (∀ a ∈ s, ‖z a‖ ≤ R) →
      ‖tsh (∑ a ∈ s, z a) - ∑ a ∈ s, tsh (z a)‖ ≤ ‖(l : ℂ_[l])‖ * R := by sorry
