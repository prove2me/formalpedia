-- Prove2me | Theorems.hex_5d.hex_54.Thm_GlobalTheory_ChartDensity_image_ball_scale
-- name    : GlobalTheory.ChartDensity.image_ball_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:44:03.741631+00:00
-- url     : https://prove2.me/theorems/5d54fa82-56e1-5cf9-a3e2-167680214c06
-- title:
--   Chart Density: image ball scale
-- statement:
--   The Chart Density construction uses the image ball scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DensityInChart.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DensityInChart.lean#L96-L101

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ChartDensity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
open scoped Pointwise

theorem GlobalTheory.ChartDensity.image_ball_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : Measure V) [l.IsAddHaarMeasure]
    (L : E ≃L[ℝ] V) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    l (L '' Metric.ball 0 (s * r)) = ENNReal.ofReal (s ^ Module.finrank ℝ V) * l (L '' Metric.ball 0 r) := by sorry
