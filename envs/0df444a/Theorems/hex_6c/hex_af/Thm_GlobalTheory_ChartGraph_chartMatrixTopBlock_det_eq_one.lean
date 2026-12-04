-- Prove2me | Theorems.hex_6c.hex_af.Thm_GlobalTheory_ChartGraph_chartMatrixTopBlock_det_eq_one
-- name    : GlobalTheory.ChartGraph.chartMatrixTopBlock_det_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:42:23.774516+00:00
-- url     : https://prove2.me/theorems/6cafe36a-1a17-5882-820b-53f5fab60c16
-- title:
--   Chart Graph: chart Matrix Top Block det eq one
-- statement:
--   The Chart Graph construction uses the chart Matrix Top Block det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartFirstColumnsEqGraphTimesTopBlock.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartFirstColumnsEqGraphTimesTopBlock.lean#L9-L22

import Mathlib
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBottomLeftBlock
import Definitions.hex_b7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFirstColumnsEqGraphTimesTopBlock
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ChartGraph.chartMatrixTopBlock_det_eq_one (X : Data E r) (z : V (nd X)) (τ : X.Ψ) : (chartMatrixTopBlock X z τ).det = 1 := by sorry
