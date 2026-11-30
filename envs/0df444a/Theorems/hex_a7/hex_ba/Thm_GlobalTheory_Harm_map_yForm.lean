-- Prove2me | Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Harm_map_yForm
-- name    : GlobalTheory.Harm.map_yForm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:31:33.741985+00:00
-- url     : https://prove2.me/theorems/a7ba7879-0fed-4db7-9242-8ae191d72218
-- title:
--   Harm: map y Form
-- statement:
--   The Harm construction uses the map y Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L135-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L135-L136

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

theorem GlobalTheory.Harm.map_yForm (f : R →+* S) (t : T) (b : Fin q) (φ : κ → R) :
    MvPolynomial.map f (yForm t b φ : Poly R T p q κ) = yForm t b (f ∘ φ) := by sorry
