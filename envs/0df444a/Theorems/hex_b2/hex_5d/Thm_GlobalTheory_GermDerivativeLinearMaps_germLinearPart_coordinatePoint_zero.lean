-- Prove2me | Theorems.hex_b2.hex_5d.Thm_GlobalTheory_GermDerivativeLinearMaps_germLinearPart_coordinatePoint_zero
-- name    : GlobalTheory.GermDerivativeLinearMaps.germLinearPart_coordinatePoint_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:36:43.181127+00:00
-- url     : https://prove2.me/theorems/b25d47ae-3d01-4333-aeac-35cf8927b92a
-- title:
--   Germ Derivative Linear Maps: germ Linear Part coordinate Point zero
-- statement:
--   The Germ Derivative Linear Maps construction uses the germ Linear Part coordinate Point zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GermLinearPartCoordinatePointZero.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GermLinearPartCoordinatePointZero.lean#L80-L81

import Mathlib
import Definitions.hex_61.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_AdjointCanonicalGauge
import Definitions.hex_72.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LogExpAdaptedGauge
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcAdd
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BetaHSumSmulRight
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalCompApplyEqMvPowerSeriesSubst
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_42.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermLinearPartCoordinatePointZero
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
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.GermDerivativeLinearMaps
variable {k : Type} [CommRing k] [Algebra ℚ k] {d : ℕ}

theorem GlobalTheory.GermDerivativeLinearMaps.germLinearPart_coordinatePoint_zero : dLin (pt k (n := 1) d 0) = 1 := by sorry
