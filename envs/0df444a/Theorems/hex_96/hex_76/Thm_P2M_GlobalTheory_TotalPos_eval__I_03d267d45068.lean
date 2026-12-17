-- Prove2me | Theorems.hex_96.hex_76.Thm_P2M_GlobalTheory_TotalPos_eval__I_03d267d45068
-- name    : P2M_GlobalTheory_TotalPos_eval__I_03d267d45068
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:50:00.004256+00:00
-- url     : https://prove2.me/theorems/9676f410-7b75-5c33-9acc-ed18c9cd6f11
-- title:
--   P2 M Global Theory Total Pos eval  I 03d267d45068: P2 M Global Theory Total Pos eval  I 03d267d45068
-- statement:
--   The P2 M Global Theory Total Pos eval  I 03d267d45068 construction uses the P2 M Global Theory Total Pos eval  I 03d267d45068 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartFormEquation.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartFormEquation.lean#L25-L30

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_b9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasPullbackEqChartExpressionStatement
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCubicalStatementStatement
import Definitions.hex_68.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsMapHolomorphic
import Definitions.hex_ce.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartDifferentiableExponentialStatement
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartHolomorphicOnCoverStatement
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TotalPos
open GlobalTheory
variable {n m : ℕ}

theorem P2M_GlobalTheory_TotalPos_eval__I_03d267d45068 (α : CxForm.Alt n) (ξ : V n) :
    eval₂ α ξ (Complex.I • ξ) = 2 * HermFrame.form (hermMat α) ξ ξ := by sorry

alias «GlobalTheory».«TotalPos».«eval₂_I» := P2M_GlobalTheory_TotalPos_eval__I_03d267d45068
