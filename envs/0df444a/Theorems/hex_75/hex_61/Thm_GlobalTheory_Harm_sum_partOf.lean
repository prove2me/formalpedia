-- Prove2me | Theorems.hex_75.hex_61.Thm_GlobalTheory_Harm_sum_partOf
-- name    : GlobalTheory.Harm.sum_partOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:33:26.030149+00:00
-- url     : https://prove2.me/theorems/75615ff1-606a-4760-baa7-92c45a27707e
-- title:
--   Harm: sum part Of
-- statement:
--   The Harm construction uses the sum part Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L191-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L191-L194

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

theorem GlobalTheory.Harm.sum_partOf {m : ℕ} (c : Fin m → ℕ) : ∑ a, partOf c a = partSize c := by sorry
