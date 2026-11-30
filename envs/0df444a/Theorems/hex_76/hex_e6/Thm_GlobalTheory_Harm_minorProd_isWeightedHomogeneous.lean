-- Prove2me | Theorems.hex_76.hex_e6.Thm_GlobalTheory_Harm_minorProd_isWeightedHomogeneous
-- name    : GlobalTheory.Harm.minorProd_isWeightedHomogeneous
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:32:04.659578+00:00
-- url     : https://prove2.me/theorems/76e66056-72af-4559-b48f-099aa3137a68
-- title:
--   Harm: minor Prod is Weighted Homogeneous
-- statement:
--   The Harm construction uses the minor Prod is Weighted Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L242-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L242-L252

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
variable [Fintype κ] {M : Type*} [AddCommMonoid M]

theorem GlobalTheory.Harm.minorProd_isWeightedHomogeneous [Fintype T] (w : T → Fin p ⊕ Fin q → M)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    IsWeightedHomogeneous (rowWeight w) (minorProd c c' ε φ)
      (∑ t, ((∑ a, partOf (c t) a • w t (Sum.inl a)) + ∑ b, partOf (c' t) b • w t (Sum.inr b))) := by sorry
