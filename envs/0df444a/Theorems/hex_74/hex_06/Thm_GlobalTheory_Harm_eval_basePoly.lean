-- Prove2me | Theorems.hex_74.hex_06.Thm_GlobalTheory_Harm_eval_basePoly
-- name    : GlobalTheory.Harm.eval_basePoly
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:31:30.162093+00:00
-- url     : https://prove2.me/theorems/74064971-d495-4af7-976a-fc266ca8dec3
-- title:
--   Harm: eval base Poly
-- statement:
--   The Harm construction uses the eval base Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L508-L523
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L508-L523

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

theorem GlobalTheory.Harm.eval_basePoly :
    eval (fun v : Var T p q (Fin n) =>
      Sum.elim (baseCovec R h) (baseVec R h) v.2.1 v.2.2) (basePoly R h c c') = 1 := by sorry
