-- Prove2me | Theorems.hex_bf.hex_38.Thm_GlobalTheory_ChainLog_dbarAt_fun
-- name    : GlobalTheory.ChainLog.dbarAt_fun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:16:25.96294+00:00
-- url     : https://prove2.me/theorems/bf380ac0-a934-5bbe-98c3-26a8139f41a1
-- title:
--   Chain Log: dbar At fun
-- statement:
--   The Chain Log construction uses the dbar At fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcLogPlusConstant.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcLogPlusConstant.lean#L31-L35

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Definitions.hex_10.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogPlusConstant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.ChainLog

theorem GlobalTheory.ChainLog.dbarAt_fun {n : ℕ} (g : V n → ℂ) (v : V n) :
    dbarAt (fun x => algebraMap ℂ (Alt n) (g x)) v = ∑ b, GlobalTheory.dbar g v (GlobalTheory.GoodMetric.coordVec b) • dzb b := by sorry
