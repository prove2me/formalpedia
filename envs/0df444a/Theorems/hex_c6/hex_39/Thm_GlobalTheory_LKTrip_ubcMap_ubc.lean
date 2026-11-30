-- Prove2me | Theorems.hex_c6.hex_39.Thm_GlobalTheory_LKTrip_ubcMap_ubc
-- name    : GlobalTheory.LKTrip.ubcMap_ubc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:55:24.044019+00:00
-- url     : https://prove2.me/theorems/c63938f9-2018-430f-bc88-91bc7a8cd72f
-- title:
--   LKTrip: ubc Map ubc
-- statement:
--   The LKTrip construction uses the ubc Map ubc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L350-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L350-L359

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
variable {C : Type} [Ring C] [Algebra ℚ C] (star : C →+* Cᵐᵒᵖ)
variable {star}

theorem GlobalTheory.LKTrip.ubcMap_ubc {R R' : Type} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R')
    (g : UQpts star) : ubcMap f (ubc R g) = ubc R' g := by sorry
