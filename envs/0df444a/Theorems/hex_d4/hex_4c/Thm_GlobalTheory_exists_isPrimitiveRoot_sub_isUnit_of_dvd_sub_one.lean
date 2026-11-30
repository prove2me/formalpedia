-- Prove2me | Theorems.hex_d4.hex_4c.Thm_GlobalTheory_exists_isPrimitiveRoot_sub_isUnit_of_dvd_sub_one
-- name    : GlobalTheory.exists_isPrimitiveRoot_sub_isUnit_of_dvd_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:30:12.854927+00:00
-- url     : https://prove2.me/theorems/d44c3f4a-5b98-472d-b2af-04fb45350e32
-- title:
--   Global Theory: exists is Primitive Root sub is Unit of dvd sub one
-- statement:
--   The Global Theory construction uses the exists is Primitive Root sub is Unit of dvd sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne.lean#L8-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne.lean#L8-L62

import Mathlib
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory
open IsLocalRing Polynomial

theorem GlobalTheory.exists_isPrimitiveRoot_sub_isUnit_of_dvd_sub_one {l : ℕ} {O : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hl : l.Prime) (hu : ¬ IsUnit (l : O)) (e : ℕ) (he : e ∣ l - 1) :
    ∃ ω : O, IsPrimitiveRoot ω e ∧
      ∀ i j : ℕ, i < e → j < e → i ≠ j → IsUnit (ω ^ i - ω ^ j) := by sorry
