-- Prove2me | Theorems.hex_c3.hex_57.Thm_GlobalTheory_FlagCh2Ring_psum_two
-- name    : GlobalTheory.FlagCh2Ring.psum_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:17.758493+00:00
-- url     : https://prove2.me/theorems/c357af80-0e29-5bf8-9f1a-d946310f3c2d
-- title:
--   Flag Ch2 Ring: psum two
-- statement:
--   The Flag Ch2 Ring construction uses the psum two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeSecondChernFlag.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeSecondChernFlag.lean#L26-L37

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_21.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometric
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_47.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqOfExactRealFormCurveStatement
import Definitions.hex_13.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBottChernShortExactStatement
import Definitions.hex_e6.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeSecondChernFlag
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_KS_AdjDlog_psum_two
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
open GlobalTheory GlobalTheory.FlagCh2Ring
open MvPolynomial

theorem GlobalTheory.FlagCh2Ring.psum_two (r : ℕ) : psum (Fin r) ℚ 2 = esymm (Fin r) ℚ 1 ^ 2 - 2 * esymm (Fin r) ℚ 2 := by sorry
