-- Prove2me | Theorems.hex_a7.hex_c8.Thm_LateralTheory_E_LSurjChartPf_bij_iff
-- name    : LateralTheory.E.LSurjChartPf.bij_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:28:18.931057+00:00
-- url     : https://prove2.me/theorems/a7c865d4-093c-56b4-9b5c-1dacdfb560dc
-- title:
--   LSurj Chart Pf: bij iff
-- statement:
--   The LSurj Chart Pf construction uses the bij iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts/EtaleSurjectiveChartOfFiniteChartSurj.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts/EtaleSurjectiveChartOfFiniteChartSurj.lean#L7-L20

import Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts
import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LSurjChartPf

theorem LateralTheory.E.LSurjChartPf.bij_iff {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] (S : Subalgebra A A') (r : S) :
    Function.Bijective (Localization.awayMap S.val.toRingHom r) ↔ ∀ x : A', ∃ m : ℕ, r.1 ^ m * x ∈ S := by sorry
