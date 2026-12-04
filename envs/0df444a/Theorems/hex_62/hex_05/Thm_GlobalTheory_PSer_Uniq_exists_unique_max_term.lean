-- Prove2me | Theorems.hex_62.hex_05.Thm_GlobalTheory_PSer_Uniq_exists_unique_max_term
-- name    : GlobalTheory.PSer.Uniq.exists_unique_max_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:17.702893+00:00
-- url     : https://prove2.me/theorems/6205ff10-af55-5037-a30e-ee4db3c85515
-- title:
--   Uniq: exists unique max term
-- statement:
--   The Uniq construction uses the exists unique max term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueMaxTermUntiltFrobeniusSeries.lean#L66-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueMaxTermUntiltFrobeniusSeries.lean#L66-L158

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4f.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueMaxTermUntiltFrobeniusSeries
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
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.Uniq

theorem GlobalTheory.PSer.Uniq.exists_unique_max_term : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (s : ℝ), 2 ≤ h → 0 < s → s < 1 →
    ∃ j : ℕ, j < 2 ∧ ∃ n₀ : ℤ, ∀ n : ℤ, n ≠ n₀ →
      ‖(l : ℂ_[l])‖ ^ (-n) * s ^ ((l : ℝ) ^ (n * h + j : ℤ)) <
        ‖(l : ℂ_[l])‖ ^ (-n₀) * s ^ ((l : ℝ) ^ (n₀ * h + j : ℤ)) := by sorry
