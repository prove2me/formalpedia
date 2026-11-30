-- Prove2me | Theorems.hex_aa.hex_c8.Thm_LateralTheory_E_FiniteChartSurjPf_isUnit_of_mk
-- name    : LateralTheory.E.FiniteChartSurjPf.isUnit_of_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:16.238667+00:00
-- url     : https://prove2.me/theorems/aac83b68-ba00-40de-80e4-deb8d22c930f
-- title:
--   Finite Chart Surj Pf: is Unit of mk
-- statement:
--   The Finite Chart Surj Pf construction uses the is Unit of mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L123-L131

import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Definitions.hex_bf.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_FiniteChartSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.FiniteChartSurjPf
open LateralTheory.E.LSurjChartPf

theorem LateralTheory.E.FiniteChartSurjPf.isUnit_of_mk {A : Type} [CommRing A] {I : Ideal A} (hI : I ≤ Ideal.jacobson ⊥) (a : A)
    (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by sorry
