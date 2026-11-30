-- Prove2me | Theorems.hex_6c.hex_66.Thm_GlobalTheory_PlaceInt_isAdicComplete_mvPowerSeries_finite
-- name    : GlobalTheory.PlaceInt.isAdicComplete_mvPowerSeries_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:58:56.689409+00:00
-- url     : https://prove2.me/theorems/6c6684a6-7f44-5316-837a-e514e4c545c5
-- title:
--   Place Int: is Adic Complete mv Power Series finite
-- statement:
--   The Place Int construction uses the is Adic Complete mv Power Series finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MvPowerSeriesSubstConstTermsLocalAlgHomSpec.lean#L20-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MvPowerSeriesSubstConstTermsLocalAlgHomSpec.lean#L20-L56

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt
variable {V : Type} [CommRing V] [IsLocalRing V]
variable [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V]

theorem GlobalTheory.PlaceInt.isAdicComplete_mvPowerSeries_finite (τ : Type) [Finite τ] :
    IsAdicComplete (maximalIdeal (MvPowerSeries τ V)) (MvPowerSeries τ V) := by sorry
