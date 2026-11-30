-- Prove2me | Theorems.hex_c9.hex_d6.Thm_GlobalTheory_SchwartzWeakSeq_eventually_norm_lt_on_compact
-- name    : GlobalTheory.SchwartzWeakSeq.eventually_norm_lt_on_compact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:04:41.961544+00:00
-- url     : https://prove2.me/theorems/c9d6f56b-a1e0-549f-9830-b244b13202d0
-- title:
--   Schwartz Weak Seq: eventually norm lt on compact
-- statement:
--   The Schwartz Weak Seq construction uses the eventually norm lt on compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L45-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L45-L64

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open GlobalTheory.SchwartzWeakSeq

theorem GlobalTheory.SchwartzWeakSeq.eventually_norm_lt_on_compact {V G : Type} [NormedAddCommGroup V] [NormedAddCommGroup G]
    (h : ℕ → V → G) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ j x y, ‖h j x - h j y‖ ≤ L * ‖x - y‖)
    (hp : ∀ x, Tendsto (fun j => h j x) atTop (𝓝 0)) (K : Set V) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ x ∈ K, ‖h j x‖ < ε := by sorry
