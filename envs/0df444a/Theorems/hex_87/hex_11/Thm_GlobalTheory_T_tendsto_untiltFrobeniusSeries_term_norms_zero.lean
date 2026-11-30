-- Prove2me | Theorems.hex_87.hex_11.Thm_GlobalTheory_T_tendsto_untiltFrobeniusSeries_term_norms_zero
-- name    : GlobalTheory.T.tendsto_untiltFrobeniusSeries_term_norms_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:51.494657+00:00
-- url     : https://prove2.me/theorems/871152e6-0e26-56be-83e2-72e55838d936
-- title:
--   T: tendsto untilt Frobenius Series term norms zero
-- statement:
--   The T construction uses the tendsto untilt Frobenius Series term norms zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoUntiltFrobeniusSeriesTermNormsZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoUntiltFrobeniusSeriesTermNormsZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoUntiltFrobeniusSeriesTermNormsZero
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_29.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoUntiltFrobeniusSeriesTermNormsZeroStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_untiltFrobeniusSeries_term_norms_zero : ∀ (l : ℕ) [Fact l.Prime] (h j : ℕ) (r : ℝ), 1 ≤ h → 0 ≤ r → r < 1 → Filter.Tendsto (fun n : ℤ => ‖(l : ℂ_[l])‖ ^ (-n) * r ^ ((l : ℝ) ^ (n * h + j : ℤ))) Filter.cofinite (nhds 0) := by sorry
