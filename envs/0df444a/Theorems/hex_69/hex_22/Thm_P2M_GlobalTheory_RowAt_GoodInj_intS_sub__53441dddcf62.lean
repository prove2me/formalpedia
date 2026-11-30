-- Prove2me | Theorems.hex_69.hex_22.Thm_P2M_GlobalTheory_RowAt_GoodInj_intS_sub__53441dddcf62
-- name    : P2M_GlobalTheory_RowAt_GoodInj_intS_sub__53441dddcf62
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:47.650776+00:00
-- url     : https://prove2.me/theorems/6922f721-d959-5d6c-b3a5-59aa83fd402b
-- title:
--   P2 M Global Theory Row At Good Inj int S sub  53441dddcf62: P2 M Global Theory Row At Good Inj int S sub  53441dddcf62
-- statement:
--   The P2 M Global Theory Row At Good Inj int S sub  53441dddcf62 construction uses the P2 M Global Theory Row At Good Inj int S sub  53441dddcf62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RawChartTangentMaximalIdealOfNonDegenerate.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RawChartTangentMaximalIdealOfNonDegenerate.lean#L76-L77

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesLthPowerOfPderivVanishModMaximalStatement
import Definitions.hex_00.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLogStatement
import Definitions.hex_34.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximalStatement
import Definitions.hex_92.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RawChartTangentMaximalIdealOfNonDegenerate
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

theorem P2M_GlobalTheory_RowAt_GoodInj_intS_sub__53441dddcf62 {τ : Type} {F G : MvPowerSeries τ C} (hF : IntS V F) (hG : IntS V G) : IntS V (F - G) := by sorry

alias «GlobalTheory».«RowAt».«GoodInj».«intS_sub'» := P2M_GlobalTheory_RowAt_GoodInj_intS_sub__53441dddcf62
