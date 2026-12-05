-- Prove2me | Theorems.hex_9f.hex_4c.Thm_GlobalTheory_T_untiltFrobeniusLaurentSeries_natCombination_approx
-- name    : GlobalTheory.T.untiltFrobeniusLaurentSeries_natCombination_approx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:41:41.57339+00:00
-- url     : https://prove2.me/theorems/9f4c03f1-5861-57c4-97b1-2e942ec29a41
-- title:
--   T: untilt Frobenius Laurent Series nat Combination approx
-- statement:
--   The T construction uses the untilt Frobenius Laurent Series nat Combination approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusLaurentSeriesNatCombinationApproxStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusLaurentSeriesNatCombinationApproxStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesNatCombinationApprox
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_16.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesNatCombinationApproxStatement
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

theorem GlobalTheory.T.untiltFrobeniusLaurentSeries_natCombination_approx : ∀ (l : ℕ) [Fact l.Prime] (h j d : ℕ) (r : ℝ) (x : Fin d → Fl l) (n : Fin d → ℕ), 1 ≤ h → 0 ≤ r → r < 1 → (∀ a, ‖sh (x a)‖ ≤ r) → ‖sh (∑ a, n a • x a)‖ ≤ r ∧ ‖lam h j (∑ a, n a • x a) - ∑ a, (n a : ℂ_[l]) * lam h j (x a)‖ ≤ ‖(l : ℂ_[l])‖ * gam l h j r := by sorry
