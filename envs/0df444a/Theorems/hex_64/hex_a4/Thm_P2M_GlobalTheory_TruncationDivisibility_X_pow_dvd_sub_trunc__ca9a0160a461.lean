-- Prove2me | Theorems.hex_64.hex_a4.Thm_P2M_GlobalTheory_TruncationDivisibility_X_pow_dvd_sub_trunc__ca9a0160a461
-- name    : P2M_GlobalTheory_TruncationDivisibility_X_pow_dvd_sub_trunc__ca9a0160a461
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:24:39.093386+00:00
-- url     : https://prove2.me/theorems/64a466a8-6434-5a96-a3ad-91d475b280a8
-- title:
--   P2 M Global Theory Truncation Divisibility X pow dvd sub trunc  ca9a0160a461: P2 M Global Theory Truncation Divisibility X pow dvd sub trunc  ca9a0160a461
-- statement:
--   The P2 M Global Theory Truncation Divisibility X pow dvd sub trunc  ca9a0160a461 construction uses the P2 M Global Theory Truncation Divisibility X pow dvd sub trunc  ca9a0160a461 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeltaRingHomPowerSeriesOfRankOneImage.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeltaRingHomPowerSeriesOfRankOneImage.lean#L20-L24

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_60.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomOfDenseDeltaCommuteLocusStatement
import Definitions.hex_66.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorffStatement
import Definitions.hex_08.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomPowerSeriesOfRankOneImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.TruncationDivisibility

theorem P2M_GlobalTheory_TruncationDivisibility_X_pow_dvd_sub_trunc__ca9a0160a461 {R : Type} [CommRing R] (x : R⟦X⟧) (n : ℕ) :
    (X : R⟦X⟧) ^ n ∣ x - (trunc n x : R⟦X⟧) := by sorry

alias «GlobalTheory».«TruncationDivisibility».«X_pow_dvd_sub_trunc'» := P2M_GlobalTheory_TruncationDivisibility_X_pow_dvd_sub_trunc__ca9a0160a461
