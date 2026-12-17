-- Prove2me | Theorems.hex_4b.hex_a9.Thm_GlobalTheory_LineFormModel_hs_small
-- name    : GlobalTheory.LineFormModel.hs_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:13.186515+00:00
-- url     : https://prove2.me/theorems/4ba99da0-8485-50c0-b396-65298d159270
-- title:
--   Line Form Model: hs small
-- statement:
--   The Line Form Model construction uses the hs small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ChernFormSecondChernClass.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ChernFormSecondChernClass.lean#L32-L36

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapRAevalIsHomogeneousFiveVars
import Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_6c.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConstantOneMemNonvanishing_2c1d0ce2c167870e
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernFormSecondChernClass
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CovTest.SwapLine
open GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineFormModel

theorem GlobalTheory.LineFormModel.hs_small (a b : ℝ) : aeval ![a + b, a * b] (hs 0) = 1 ∧ aeval ![a + b, a * b] (hs 1) = a + b ∧
    aeval ![a + b, a * b] (hs 3) = a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ∧
    aeval ![a + b, a * b] (hs 4) = a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ∧
    aeval ![a + b, a * b] (hs 5) = a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 := by sorry
