-- Prove2me | Theorems.hex_d7.hex_d6.Thm_GlobalTheory_T_integrableOn_poincareAreaDensity_punctured_disc
-- name    : GlobalTheory.T.integrableOn_poincareAreaDensity_punctured_disc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:06:36.773313+00:00
-- url     : https://prove2.me/theorems/d7d664b6-f37a-508b-b005-34b2d7ae70ca
-- title:
--   T: integrable On poincare Area Density punctured disc
-- statement:
--   The T construction uses the integrable On poincare Area Density punctured disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnPoincareAreaDensityPuncturedDiscStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnPoincareAreaDensityPuncturedDiscStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ee.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPoincareAreaDensityPuncturedDisc
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPoincareAreaDensityPuncturedDiscStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrableOn_poincareAreaDensity_punctured_disc : IntegrableOn (fun z : ℂ => (‖z‖ * |Real.log ‖z‖|)⁻¹ ^ 2) (Metric.closedBall 0 (1 / 2)) := by sorry
