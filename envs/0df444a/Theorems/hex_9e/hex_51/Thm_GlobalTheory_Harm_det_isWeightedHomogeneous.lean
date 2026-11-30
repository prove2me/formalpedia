-- Prove2me | Theorems.hex_9e.hex_51.Thm_GlobalTheory_Harm_det_isWeightedHomogeneous
-- name    : GlobalTheory.Harm.det_isWeightedHomogeneous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:29:56.975402+00:00
-- url     : https://prove2.me/theorems/9e512604-a305-4b47-9d85-acfb059df6c9
-- title:
--   Harm: det is Weighted Homogeneous
-- statement:
--   The Harm construction uses the det is Weighted Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L229-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L229-L240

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

theorem GlobalTheory.Harm.det_isWeightedHomogeneous {σ ι : Type*} [Fintype ι] [DecidableEq ι] (w : σ → M)
    (A : Matrix ι ι (MvPolynomial σ R)) (u : ι → M)
    (h : ∀ a b, IsWeightedHomogeneous w (A a b) (u a)) :
    IsWeightedHomogeneous w A.det (∑ a, u a) := by sorry
