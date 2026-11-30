-- Prove2me | Theorems.hex_56.hex_d2.Thm_GlobalTheory_onto_OC_additive_poly
-- name    : GlobalTheory.onto_OC_additive_poly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T23:13:18.38695+00:00
-- url     : https://prove2.me/theorems/56d22ea4-82b0-4792-8e23-454b885b5f1a
-- title:
--   Global Theory: onto OC additive poly
-- statement:
--   The Global Theory construction uses the onto OC additive poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OntoOCAdditivePoly.lean#L5-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OntoOCAdditivePoly.lean#L5-L46

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardRootsClosedBallBoundsUltrametricStatement
import Definitions.hex_46.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OntoOCAdditivePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial

theorem GlobalTheory.onto_OC_additive_poly : ∀ (l : ℕ) [Fact l.Prime] (E N : ℕ) (a : ℕ → ℂ_[l]), N ≤ E → (∀ k, k ≤ E → ‖a k‖ ≤ 1) → ‖a N‖ = 1 → ∀ b : ℂ_[l], ‖b‖ ≤ 1 → ∃ W : ℂ_[l], ‖W‖ ≤ 1 ∧ ∑ k ∈ Finset.range (E + 1), a k * W ^ l ^ k = b := by sorry
