-- Prove2me | Theorems.hex_c8.hex_7e.Thm_GlobalTheory_T_eulerInverse_powerSeries_eval_one
-- name    : GlobalTheory.T.eulerInverse_powerSeries_eval_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:38:28.92488+00:00
-- url     : https://prove2.me/theorems/c87eb391-0682-5860-bbde-3eeeaa411c48
-- title:
--   T: euler Inverse power Series eval one
-- statement:
--   The T construction uses the euler Inverse power Series eval one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerInversePowerSeriesEvalOneStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerInversePowerSeriesEvalOneStatement.lean#L5-L8

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerInversePowerSeriesEvalOne
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_94.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerInversePowerSeriesEvalOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eulerInverse_powerSeries_eval_one : ∀ {ι : Type} [Fintype ι] (c : ℕ → ℂ), (Summable fun d => ‖c d‖) → ∀ (Q : ι → ℂ),
    PowerSeries.mk c * ∏ p, (1 - PowerSeries.C (Q p) * PowerSeries.X) = 1 →
    (∏ p, (1 - Q p)) ≠ 0 ∧ HasSum c (∏ p, (1 - Q p))⁻¹ := by sorry
