-- Prove2me | Theorems.hex_51.hex_6e.Thm_GlobalTheory_NewPrime_LocalRing_isLocalRing_of_map
-- name    : GlobalTheory.NewPrime.LocalRing.isLocalRing_of_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:58:46.155486+00:00
-- url     : https://prove2.me/theorems/516e066b-964c-52fb-9f52-5eabf1992abd
-- title:
--   Local Ring: is Local Ring of map
-- statement:
--   The Local Ring construction uses the is Local Ring of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L25-L34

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

theorem GlobalTheory.NewPrime.LocalRing.isLocalRing_of_map {A L : Type} [CommRing A] [Finite A] [CommRing L] [IsDomain L]
    (ψ : A →+* L) (h : ∀ x, ψ x = 0 → IsNilpotent x) : IsLocalRing A := by sorry
