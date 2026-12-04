-- Prove2me | Theorems.hex_cb.hex_90.Thm_GlobalTheory_ColApprox_substTwoPointsPowerSeries_zero_of_vanish_first_axis
-- name    : GlobalTheory.ColApprox.substTwoPointsPowerSeries_zero_of_vanish_first_axis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:11:31.211487+00:00
-- url     : https://prove2.me/theorems/cb90e388-401b-5fba-96f1-8692a37eb17f
-- title:
--   Col Approx: subst Two Points Power Series zero of vanish first axis
-- statement:
--   The Col Approx construction uses the subst Two Points Power Series zero of vanish first axis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L62-L70

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}

theorem GlobalTheory.ColApprox.substTwoPointsPowerSeries_zero_of_vanish_first_axis {a : Fin d → MvPowerSeries τ C} (ha : NC a) {h : PS C 2 d}
    (hh : ev (n := 1) ![pt C d 0, 0] h = 0) : ev2 a 0 h = 0 := by sorry
