-- Prove2me | Theorems.hex_4e.hex_5b.Thm_GlobalTheory_IntChartTrunc_intChart_frTrunc_exists
-- name    : GlobalTheory.IntChartTrunc.intChart_frTrunc_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:38:41.974468+00:00
-- url     : https://prove2.me/theorems/4e5b17dd-14da-5a02-805e-d55ad8418291
-- title:
--   Int Chart Trunc: int Chart fr Trunc exists
-- statement:
--   The Int Chart Trunc construction uses the int Chart fr Trunc exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IntChartFrTruncExists.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IntChartFrTruncExists.lean#L15-L17

import Mathlib
import Definitions.hex_76.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartTransportSt
import Definitions.hex_07.hex_16.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartSt
import Definitions.hex_b7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntChartFrTrunc
import Definitions.hex_ad.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralChartTransportToFramedPointStatement
import Definitions.hex_7b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralChartsCompleteDvrStatement
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntChartFrTruncExists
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
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1

theorem GlobalTheory.IntChartTrunc.intChart_frTrunc_exists : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), ∃ C : IntegralChartA3 Xo c T io y, FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT := by sorry
