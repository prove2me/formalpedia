-- Prove2me | Theorems.hex_aa.hex_79.Thm_LateralTheory_E_LSurjChartPf_fg_sup
-- name    : LateralTheory.E.LSurjChartPf.fg_sup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:22.810139+00:00
-- url     : https://prove2.me/theorems/aa79a1af-bdca-5475-aa85-f6177fb1a05c
-- title:
--   LSurj Chart Pf: fg sup
-- statement:
--   The LSurj Chart Pf construction uses the fg sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts/EtaleSurjectiveChartOfFiniteChartSurj.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts/EtaleSurjectiveChartOfFiniteChartSurj.lean#L22-L29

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

theorem LateralTheory.E.LSurjChartPf.fg_sup {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] {ι : Type} (s : Finset ι)
    (S : ι → Subalgebra A A') (h : ∀ i ∈ s, (S i).toSubmodule.FG) : (s.sup S).toSubmodule.FG := by sorry
