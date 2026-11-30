-- Prove2me | Theorems.hex_77.hex_95.Thm_GlobalTheory_Harm_linearIndependent_baseVec
-- name    : GlobalTheory.Harm.linearIndependent_baseVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:31:23.216493+00:00
-- url     : https://prove2.me/theorems/779526de-655b-52dc-b523-417af18470d9
-- title:
--   Harm: linear Independent base Vec
-- statement:
--   The Harm construction uses the linear Independent base Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L456-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L456-L459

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

theorem GlobalTheory.Harm.linearIndependent_baseVec (h : p + q ≤ n) : LinearIndependent R (baseVec R h) := by sorry
