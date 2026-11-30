-- Prove2me | Theorems.hex_7c.hex_4e.Thm_UpperTheory_V_Ws_exists_mem_powerSeries_char_ratios_not_isOfFinOrder
-- name    : UpperTheory.V.Ws.exists_mem_powerSeries_char_ratios_not_isOfFinOrder
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:46.24929+00:00
-- url     : https://prove2.me/theorems/7c4ebb47-0216-5687-b088-066026230e88
-- title:
--   Ws: exists mem power Series char ratios not is Of Fin Order
-- statement:
--   The Ws construction uses the exists mem power Series char ratios not is Of Fin Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/ExistsMemPowerSeriesCharRatiosNotIsOfFinOrder.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/ExistsMemPowerSeriesCharRatiosNotIsOfFinOrder.lean#L19-L51

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_7a.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CommonFree
import Definitions.hex_7d.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_OneUnitTF
import Definitions.hex_87.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_StabilizerIndexBounds_ExistsMemPowerSeriesCharRatiosNotIsOfFinOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial Matrix UpperTheory.V

theorem UpperTheory.V.Ws.exists_mem_powerSeries_char_ratios_not_isOfFinOrder :
    ∀ (l : ℕ) [Fact l.Prime] (H K : Type) [Group H] [Field K] [Finite K] [CharP K l] (n : ℕ)
      (ψ : Fin n → H →* (PowerSeries K)ˣ) (N : Subgroup H),
      (∀ i j, i ≠ j → ∃ g ∈ N, PowerSeries.constantCoeff (ψ i g : PowerSeries K) = PowerSeries.constantCoeff (ψ j g : PowerSeries K) ∧
        ψ i g ≠ ψ j g) → ∃ g ∈ N, ∀ i j, i ≠ j → ¬ IsOfFinOrder (ψ i g / ψ j g) := by sorry
