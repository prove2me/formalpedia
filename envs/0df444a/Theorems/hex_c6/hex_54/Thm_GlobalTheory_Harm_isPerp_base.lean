-- Prove2me | Theorems.hex_c6.hex_54.Thm_GlobalTheory_Harm_isPerp_base
-- name    : GlobalTheory.Harm.isPerp_base
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:31:32.56354+00:00
-- url     : https://prove2.me/theorems/c6545c54-60aa-4a59-880a-73708f8ec675
-- title:
--   Harm: is Perp base
-- statement:
--   The Harm construction uses the is Perp base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L442-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L442-L449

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
variable (R T)

theorem GlobalTheory.Harm.isPerp_base (h : p + q ≤ n) :
    IsPerp (fun _ : T => baseCovec R h) (fun _ => baseVec R h) := by sorry
