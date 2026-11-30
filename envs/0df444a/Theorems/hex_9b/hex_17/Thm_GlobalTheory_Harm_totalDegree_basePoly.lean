-- Prove2me | Theorems.hex_9b.hex_17.Thm_GlobalTheory_Harm_totalDegree_basePoly
-- name    : GlobalTheory.Harm.totalDegree_basePoly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:01:46.28515+00:00
-- url     : https://prove2.me/theorems/9b17843f-3106-4eb2-8a5d-159ea44349b8
-- title:
--   Harm: total Degree base Poly
-- statement:
--   The Harm construction uses the total Degree base Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L530-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L530-L532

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
variable [Fintype T]
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)

theorem GlobalTheory.Harm.totalDegree_basePoly [Nontrivial R] :
    (basePoly R h c c').totalDegree = typeDegree c c' := by sorry
