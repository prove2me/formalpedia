-- Prove2me | Theorems.hex_7f.hex_79.Thm_GlobalTheory_PlaceInt_mem_maximalIdeal_mvPowerSeries_iff
-- name    : GlobalTheory.PlaceInt.mem_maximalIdeal_mvPowerSeries_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:58:59.413792+00:00
-- url     : https://prove2.me/theorems/7f79ce95-6745-5fc9-a922-60115645a129
-- title:
--   Place Int: mem maximal Ideal mv Power Series iff
-- statement:
--   The Place Int construction uses the mem maximal Ideal mv Power Series iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MvPowerSeriesSubstConstTermsLocalAlgHomSpec.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MvPowerSeriesSubstConstTermsLocalAlgHomSpec.lean#L14-L16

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

theorem GlobalTheory.PlaceInt.mem_maximalIdeal_mvPowerSeries_iff {τ : Type} (f : MvPowerSeries τ V) :
    f ∈ maximalIdeal (MvPowerSeries τ V) ↔ MvPowerSeries.constantCoeff f ∈ maximalIdeal V := by sorry
