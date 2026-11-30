-- Prove2me | Theorems.hex_55.hex_1e.Thm_GlobalTheory_CirclePoissonParam_contDiff_update_circleMap
-- name    : GlobalTheory.CirclePoissonParam.contDiff_update_circleMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:28:10.111108+00:00
-- url     : https://prove2.me/theorems/551ea6b7-1c48-4cb8-8dc5-56036072bada
-- title:
--   Circle Poisson Param: cont Diff update circle Map
-- statement:
--   The Circle Poisson Param construction uses the cont Diff update circle Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoissonIntegralSmoothOffAxes.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoissonIntegralSmoothOffAxes.lean#L12-L20

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_da.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoissonIntegralSmoothOffAxes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff Convolution
noncomputable section
open GlobalTheory GlobalTheory.CirclePoissonParam
open Real

theorem GlobalTheory.CirclePoissonParam.contDiff_update_circleMap {e : ℕ} (i : Fin e) (r : ℝ) :
    ContDiff ℝ ∞ (fun q : (Fin e → ℂ) × ℝ => Function.update q.1 i (circleMap 0 r q.2)) := by sorry
