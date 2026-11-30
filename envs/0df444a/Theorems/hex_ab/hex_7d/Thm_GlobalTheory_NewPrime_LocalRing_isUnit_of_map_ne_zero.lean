-- Prove2me | Theorems.hex_ab.hex_7d.Thm_GlobalTheory_NewPrime_LocalRing_isUnit_of_map_ne_zero
-- name    : GlobalTheory.NewPrime.LocalRing.isUnit_of_map_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:26:32.855678+00:00
-- url     : https://prove2.me/theorems/ab7d2ac1-bb53-45f6-ac70-9002ffceeeb6
-- title:
--   Local Ring: is Unit of map ne zero
-- statement:
--   The Local Ring construction uses the is Unit of map ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L8-L23

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing

theorem GlobalTheory.NewPrime.LocalRing.isUnit_of_map_ne_zero {A L : Type} [CommRing A] [Finite A] [CommRing L] [IsDomain L]
    (ψ : A →+* L) (h : ∀ x, ψ x = 0 → IsNilpotent x) {x : A} (hx : ψ x ≠ 0) : IsUnit x := by sorry
