-- Prove2me | Theorems.hex_b3.hex_37.Thm_GlobalTheory_Harm_partOf_diffOf
-- name    : GlobalTheory.Harm.partOf_diffOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:42:06.773866+00:00
-- url     : https://prove2.me/theorems/b337bbbc-154a-4d68-a3b8-c7a840cd8041
-- title:
--   Harm: part Of diff Of
-- statement:
--   The Harm construction uses the part Of diff Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L209-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L209-L218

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

theorem GlobalTheory.Harm.partOf_diffOf {m : ℕ} {l : Fin m → ℕ} (hl : Antitone l) : partOf (diffOf l) = l := by sorry
