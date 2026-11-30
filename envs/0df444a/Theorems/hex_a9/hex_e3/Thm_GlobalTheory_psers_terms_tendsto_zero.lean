-- Prove2me | Theorems.hex_a9.hex_e3.Thm_GlobalTheory_psers_terms_tendsto_zero
-- name    : GlobalTheory.psers_terms_tendsto_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:29:07.529969+00:00
-- url     : https://prove2.me/theorems/a9e37843-503c-50a9-9abd-2c8fd68aacbe
-- title:
--   Global Theory: psers terms tendsto zero
-- statement:
--   The Global Theory construction uses the psers terms tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoUntiltFrobeniusSeriesTermNormsZero.lean#L12-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoUntiltFrobeniusSeriesTermNormsZero.lean#L12-L51

import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_d3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoUntiltFrobeniusSeriesTermNormsZero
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

theorem GlobalTheory.psers_terms_tendsto_zero : ∀ (l : ℕ) [Fact l.Prime] (h j : ℕ) (r : ℝ), 1 ≤ h → 0 ≤ r → r < 1 → Filter.Tendsto (fun n : ℤ => ‖(l : ℂ_[l])‖ ^ (-n) * r ^ ((l : ℝ) ^ (n * h + j : ℤ))) Filter.cofinite (nhds 0) := by sorry
