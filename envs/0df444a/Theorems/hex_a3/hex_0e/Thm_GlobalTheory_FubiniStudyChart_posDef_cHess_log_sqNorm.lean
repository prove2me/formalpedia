-- Prove2me | Theorems.hex_a3.hex_0e.Thm_GlobalTheory_FubiniStudyChart_posDef_cHess_log_sqNorm
-- name    : GlobalTheory.FubiniStudyChart.posDef_cHess_log_sqNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:16:07.684211+00:00
-- url     : https://prove2.me/theorems/a30e8277-8746-5286-9eee-b4efc4b93a6d
-- title:
--   Fubini Study Chart: pos Def c Hess log sq Norm
-- statement:
--   The Fubini Study Chart construction uses the pos Def c Hess log sq Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyHessianPosDefOfChart.lean#L27-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyHessianPosDefOfChart.lean#L27-L76

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_62.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernRealClosedStatement
import Definitions.hex_27.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPullback
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_3f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyHessianPosDefOfChart
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.FubiniStudyChart.posDef_cHess_log_sqNorm {n p : ℕ} (g : Fin p → V n → ℂ) (x : V n)
    (hg : ∀ i, ContDiffAt ℂ 2 (g i) x) (b : Fin p) (hb : g b x ≠ 0) (hbd : ∀ j, wd n j (g b) x = 0)
    (hinj : ∀ ξ : Fin n → ℂ, (∀ a, ∑ j, wd n j (g a) x * ξ j = 0) → ξ = 0) :
    (cHess n (fun v => ((Real.log (sqNorm fun i => g i v) : ℝ) : ℂ)) x).PosDef := by sorry
