-- Prove2me | Theorems.hex_d0.hex_9c.Thm_GlobalTheory_TotalPos_hermMat_isHermitian
-- name    : GlobalTheory.TotalPos.hermMat_isHermitian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:55:42.974512+00:00
-- url     : https://prove2.me/theorems/d09c1dc0-4cc4-5478-955e-a3a97d83bd6f
-- title:
--   Total Pos: herm Mat is Hermitian
-- statement:
--   The Total Pos construction uses the herm Mat is Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartFormEquation.lean#L123-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartFormEquation.lean#L123-L140

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_b9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasPullbackEqChartExpressionStatement
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCubicalStatementStatement
import Definitions.hex_68.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsMapHolomorphic
import Definitions.hex_ce.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartDifferentiableExponentialStatement
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartHolomorphicOnCoverStatement
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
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
open GlobalTheory.CxForm

theorem GlobalTheory.TotalPos.hermMat_isHermitian {α : CxForm.Alt n} (ht : IsType 1 1 α) (hr : IsReal α) : (hermMat α).IsHermitian := by sorry
