-- Prove2me | Theorems.hex_4c.hex_e9.Thm_GlobalTheory_Harm_eval_xForm
-- name    : GlobalTheory.Harm.eval_xForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:31:39.383217+00:00
-- url     : https://prove2.me/theorems/4ce92d89-708c-5e15-a37f-f1af3f95f8de
-- title:
--   Harm: eval x Form
-- statement:
--   The Harm construction uses the eval x Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L94-L96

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

theorem GlobalTheory.Harm.eval_xForm (z : Var T p q κ → R) (t : T) (a : Fin p) (ε : κ → R) :
    eval z (xForm t a ε) = ε ⬝ᵥ fun k => z (xVar t a k) := by sorry
