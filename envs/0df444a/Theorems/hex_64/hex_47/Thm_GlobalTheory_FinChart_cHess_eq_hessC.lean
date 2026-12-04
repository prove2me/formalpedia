-- Prove2me | Theorems.hex_64.hex_47.Thm_GlobalTheory_FinChart_cHess_eq_hessC
-- name    : GlobalTheory.FinChart.cHess_eq_hessC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:31:57.269934+00:00
-- url     : https://prove2.me/theorems/644724fd-b8af-514b-8c34-cacf3d39083f
-- title:
--   Fin Chart: c Hess eq hess C
-- statement:
--   The Fin Chart construction uses the c Hess eq hess C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnSourceIffOfDensity.lean#L24-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnSourceIffOfDensity.lean#L24-L61

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb bas)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.FinChart
open scoped ContDiff ENNReal
open GlobalTheory
open GlobalTheory.FinChart
variable {D : ℕ}

theorem GlobalTheory.FinChart.cHess_eq_hessC {f : V D → ℝ} {z : Fin D → ℂ} (hf : ContDiffAt ℝ 2 f (toV D z)) :
    cHess D (fun v => (f v : ℂ)) (toV D z) = hessC (f ∘ toV D) z := by sorry
