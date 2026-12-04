-- Prove2me | Theorems.hex_9a.hex_35.Thm_GlobalTheory_ChartGraph_zN_graphCoord_le
-- name    : GlobalTheory.ChartGraph.zN_graphCoord_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:04:28.586784+00:00
-- url     : https://prove2.me/theorems/9a35ba23-bb09-5d66-85e0-1ac9eaeb786f
-- title:
--   Chart Graph: z N graph Coord le
-- statement:
--   The Chart Graph construction uses the z N graph Coord le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartGraphCoordinatesOpNormLeOfSmall.lean#L87-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartGraphCoordinatesOpNormLeOfSmall.lean#L87-L127

import Mathlib
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBottomLeftBlock
import Definitions.hex_b7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFirstColumnsEqGraphTimesTopBlock
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGraphCoordinatesOpNormLeOfSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ChartGraph
open GlobalTheory GlobalTheory.ChartGraph
open Matrix

theorem GlobalTheory.ChartGraph.zN_graphCoord_le : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (z : V (nd X)), (r : ℝ) ^ 2 * ‖z‖ ≤ 1 / 100 → X.zN (graphCoord X z) ≤ 1 / 50 := by sorry
