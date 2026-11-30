-- Prove2me | Theorems.hex_58.hex_29.Thm_P2M_GlobalTheory_RowAt_GoodInj_intS_X__3f731ad23ab7
-- name    : P2M_GlobalTheory_RowAt_GoodInj_intS_X__3f731ad23ab7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:13:44.963212+00:00
-- url     : https://prove2.me/theorems/5829a89d-1625-5347-8ffb-37393e9b1bed
-- title:
--   P2 M Global Theory Row At Good Inj int S X  3f731ad23ab7: P2 M Global Theory Row At Good Inj int S X  3f731ad23ab7
-- statement:
--   The P2 M Global Theory Row At Good Inj int S X  3f731ad23ab7 construction uses the P2 M Global Theory Row At Good Inj int S X  3f731ad23ab7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RawChartTangentMaximalIdealOfNonDegenerate.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RawChartTangentMaximalIdealOfNonDegenerate.lean#L66-L71

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesLthPowerOfPderivVanishModMaximalStatement
import Definitions.hex_00.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLogStatement
import Definitions.hex_34.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximalStatement
import Definitions.hex_92.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RawChartTangentMaximalIdealOfNonDegenerate
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d1.hex_2e.Thm_P2M_GlobalTheory_GaugeCoef_intS_X__3d36db704e83

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
noncomputable section
open GlobalTheory GlobalTheory.RowAt GlobalTheory.RowAt.GoodInj
open GlobalTheory.RowLaw.CvEnd GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}

theorem P2M_GlobalTheory_RowAt_GoodInj_intS_X__3f731ad23ab7 {τ : Type} (s : τ) : IntS V (MvPowerSeries.X s : MvPowerSeries τ C) := by sorry

alias «GlobalTheory».«RowAt».«GoodInj».«intS_X'» := P2M_GlobalTheory_RowAt_GoodInj_intS_X__3f731ad23ab7
