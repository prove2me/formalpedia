-- Prove2me | Theorems.hex_a2.hex_36.Thm_GlobalTheory_FubiniStudyChart_toLp_eq_sum_bas
-- name    : GlobalTheory.FubiniStudyChart.toLp_eq_sum_bas
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:12:14.818166+00:00
-- url     : https://prove2.me/theorems/a236823e-0149-5bc6-9d39-4a9b6da4de00
-- title:
--   Fubini Study Chart: to Lp eq sum bas
-- statement:
--   The Fubini Study Chart construction uses the to Lp eq sum bas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyHessianPosDefOfChart.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyHessianPosDefOfChart.lean#L95-L101

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_62.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernRealClosedStatement
import Definitions.hex_27.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPullback
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_3f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyHessianPosDefOfChart
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas relCot dRel IsRelAcyclic)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernTop GlobalTheory.Points
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FubiniStudyChart
open ReciprocityTheory.L2DbarEstimates (V cHess leviV wd wdb sqNorm projPerp wJac)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open scoped GlobalTheory.ProjSpace

theorem GlobalTheory.FubiniStudyChart.toLp_eq_sum_bas (N : ℕ) (ξ : Fin N → ℂ) :
    (WithLp.toLp 2 ξ : V N) = ∑ j, ξ j • ReciprocityTheory.L2DbarEstimates.bas N j := by sorry
