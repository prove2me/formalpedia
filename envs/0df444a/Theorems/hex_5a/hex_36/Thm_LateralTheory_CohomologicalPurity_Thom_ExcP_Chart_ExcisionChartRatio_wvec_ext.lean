-- Prove2me | Theorems.hex_5a.hex_36.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_wvec_ext
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.wvec_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:08:01.548139+00:00
-- url     : https://prove2.me/theorems/5a36e58b-036c-5c23-8feb-1af8ab9a3867
-- title:
--   Excision Chart Ratio: wvec ext
-- statement:
--   The Excision Chart Ratio construction uses the wvec ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L127-L130

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
variable {d : ℕ}

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.wvec_ext {U : Scheme.{0}} {v w : WVec d U} (h0 : v.1.1 0 = w.1.1 0) (hr : ratio v = ratio w) : v = w := by sorry
