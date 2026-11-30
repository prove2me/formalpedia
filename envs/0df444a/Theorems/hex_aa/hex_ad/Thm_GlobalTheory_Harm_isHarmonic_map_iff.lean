-- Prove2me | Theorems.hex_aa.hex_ad.Thm_GlobalTheory_Harm_isHarmonic_map_iff
-- name    : GlobalTheory.Harm.isHarmonic_map_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:02:02.866448+00:00
-- url     : https://prove2.me/theorems/aaadc86b-739b-4fd7-8f71-dae6e4ecada1
-- title:
--   Harm: is Harmonic map iff
-- statement:
--   The Harm construction uses the is Harmonic map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L53-L56

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ]

theorem GlobalTheory.Harm.isHarmonic_map_iff {f : R →+* S} (hf : Function.Injective f) {P : Poly R T p q κ} :
    IsHarmonic (MvPolynomial.map f P) ↔ IsHarmonic P := by sorry
