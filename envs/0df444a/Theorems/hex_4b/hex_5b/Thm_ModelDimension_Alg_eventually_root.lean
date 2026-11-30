-- Prove2me | Theorems.hex_4b.hex_5b.Thm_ModelDimension_Alg_eventually_root
-- name    : ModelDimension.Alg.eventually_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:02.572869+00:00
-- url     : https://prove2.me/theorems/4b5b2ff0-b2c9-49c2-bcf4-52634898c598
-- title:
--   Alg: eventually root
-- statement:
--   The Alg construction uses the eventually root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EventuallyRoot.lean#L126-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EventuallyRoot.lean#L126-L244

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
variable {K : Type} [NormedField K]

theorem ModelDimension.Alg.eventually_root (hH : HenselN K) {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {T A : Type} [TopologicalSpace T]
    [CommRing A] (ev : T → (A →+* K)) (hev : ∀ r, Continuous fun t => ev t r) (f : A[X]) (t₀ : T) (x₀ : K)
    (hf : f.eval₂ (ev t₀) x₀ = 0) (hf' : f.derivative.eval₂ (ev t₀) x₀ ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ t in 𝓝 t₀, ∃ x, ‖x - x₀‖ < r ∧ f.eval₂ (ev t) x = 0 := by sorry
